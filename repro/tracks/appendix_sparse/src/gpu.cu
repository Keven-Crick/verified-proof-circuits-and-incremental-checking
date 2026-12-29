#include <cuda_runtime.h>
#include "core.hpp"
#include <gpu_backend_v1.h>
#include <dlfcn.h>
#include <cstdio>
#define OK(x) do{auto e=(x);if(e!=cudaSuccess)return 1000+int(e);}while(0)
// A one-block prepare/commit protocol. Every byte is matched before publication.
__global__ void load(const unsigned char *base,int pitch,const unsigned *len,Device *dst,int *status){
 int j=blockIdx.x,k=threadIdx.x;
 const auto *m=(const Image*)(base+size_t(j)*pitch);
 __shared__ int error;
 __shared__ unsigned char table[128];
 if(!k)error=len[j]!=sizeof(Image)?1:0;__syncthreads();
 if(len[j]!=sizeof(Image)){if(!k)status[j]=1;return;}
 if(!k&&!header(*m))atomicMax(&error,2);
 for(int i=k;i<10819;i+=blockDim.x)if(!exact(m->w[i],i))atomicMax(&error,3);
 __syncthreads();
 const int ready=!error;
 __syncthreads();
 if(ready&&k<128){
   int z=project(*m,k/4,k/2%2,k%2);
   if(z<0||z!=direct(*m,k/4,k/2%2,k%2))atomicMax(&error,4);
   table[k]=z;
 }
 __syncthreads();
 if(!error){
   for(unsigned i=k;i<sizeof(Image);i+=blockDim.x)((unsigned char*)&dst[j].m)[i]=((const unsigned char*)m)[i];
   if(k<128)dst[j].lut[k]=table[k];
 }
 if(!k)status[j]=error;
}
extern "C" int sw_load(const void* src,int pitch,const unsigned* len,Device *dst,int *status,int n,cudaStream_t stream){
 if(!src||!len||!dst||!status||n<1||n>512||pitch<43408||pitch%4||uintptr_t(src)%4)return -1;
 load<<<n,256,0,stream>>>((const unsigned char*)src,pitch,len,dst,status);OK(cudaGetLastError());return 0;
}
// Zero-copy, in-place private HC row. Preserve every byte outside the single answer lane.
__global__ void apply(const Device *d,unsigned short *h,int *err,int n){
 int j=blockIdx.x,k=threadIdx.x;
 if(j>=n)return;
 auto *v=h+size_t(j)*8192;
 __shared__ int bad,xy[3],counts[3];
 if(k==0)bad=0;
 if(k<3){xy[k]=0;counts[k]=0;}
 __syncthreads();
 for(int r=k;r<8192;r+=blockDim.x){
   int i=r-6144;int u=v[r];
   if(i<0||i>=41){if(u)atomicOr(&bad,1);}
   else if(i>=36){if(u!=0x3f80)atomicOr(&bad,2);}
   else if(u==0x3f80){
     int f=i<2?0:i<4?1:2;atomicAdd(&counts[f],1);atomicExch(&xy[f],i-2*f);
   }else if(u)atomicOr(&bad,4);
 }
 __syncthreads();
 if(k==0){
   for(int i=0;i<3;i++)if(counts[i]!=1)bad|=8;
   if(!bad)v[6144+41]=project(d->m,xy[2],xy[0],xy[1])==1?0x3f80:0;
   err[j]=bad;
 }
}
extern "C" int sw_rows(const Device* d,unsigned short *v,int *err,int n,cudaStream_t st){
 if(!d||!v||!err||n<1||n>65536)return -1;
 apply<<<n,128,0,st>>>(d,v,err,n);OK(cudaGetLastError());return 0;
}
template<bool fold> __global__ void run(const Device* d,const uint8_t *w,const int *idx,int size,int B,uint8_t *y){
 int i=blockIdx.x*blockDim.x+threadIdx.x;
 if(i>=B)return;
 int a=idx[i],b=idx[i+1];
 if(a<0||b<=a||b>size||w[b-1]!=255||!legal(w+a,b-a-1)){y[i]=255;return;}
 y[i]=scan<fold>(*d,w+a,b-a-1);
}
extern "C" int sw_run(const Device* d,const uint8_t *w,const int *idx,int size,int B,uint8_t *y,int fold,cudaStream_t st){
 if(!d||!w||!idx||!y||B<1||B>512||size<1||unsigned(fold)>1)return -1;
 if(fold)run<true><<<(B+31)/32,32,0,st>>>(d,w,idx,size,B,y);
 else run<false><<<(B+31)/32,32,0,st>>>(d,w,idx,size,B,y);
 OK(cudaGetLastError());return 0;
}
extern "C" int sw_backend_probe(const char* file,const Device *d,unsigned short *v,int *err,int n,cudaStream_t st){
 void *lib=dlopen(file,RTLD_NOW|RTLD_LOCAL);if(!lib){fprintf(stderr,"%s\n",dlerror());return 1;}
 auto create=(decltype(&gpu_backend_v1_create))dlsym(lib,"gpu_backend_v1_create");
 auto destroy=(decltype(&gpu_backend_v1_destroy))dlsym(lib,"gpu_backend_v1_destroy");
 if(!create||!destroy||!dlsym(lib,"gpu_backend_v1_forward_step"))return 2;
 GpuBackendConfig c{};c.abi_version=GPU_BACKEND_ABI_VERSION;c.peer_gpu_ordinal=~0U;c.kv_bits=8;c.kv_context_tokens=4096;
 size_t mem;OK(cudaMemGetInfo(&mem,&c.main_vram_bytes));c.reserve_bytes=2ull<<30;
 GpuBackend *b=nullptr;auto rc=create(&c,&b);
 if(rc||!b)return 100+int(rc);
 int verdict=sw_rows(d,v,err,n,st);
 OK(cudaStreamSynchronize(st));
 destroy(b);dlclose(lib);return verdict;
}

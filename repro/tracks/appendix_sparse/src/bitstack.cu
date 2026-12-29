#include <cuda_runtime.h>
#include "core.hpp"
// A warp derives the 128-bit table directly from the already admitted
// projection. The four ballot results reside in per-thread registers.
__global__ void stackKernel(const Device* __restrict__ bank,const uint8_t* __restrict__ wire,
 const int* __restrict__ base,int bytes,int batch,uint8_t* __restrict__ answer){
 int lane=threadIdx.x,i=blockIdx.x*32+lane;
 unsigned r0=__ballot_sync(0xffffffff,bank->lut[lane]);
 unsigned r1=__ballot_sync(0xffffffff,bank->lut[32+lane]);
 unsigned r2=__ballot_sync(0xffffffff,bank->lut[64+lane]);
 unsigned r3=__ballot_sync(0xffffffff,bank->lut[96+lane]);
 if(i>=batch)return;
 int begin=base[i],stop=base[i+1];
 if(begin<0||stop<=begin||stop>bytes||stop-begin>8193||wire[stop-1]!=255){
    answer[i]=255;return;
 }
 int depth=0;
 unsigned long long stack=0;unsigned invalid=0;
 #pragma unroll 8
 for(int k=begin;k<stop-1;k++){
   unsigned v=wire[k];
   unsigned bits=(v&16)?((v&8)?r3:r2):((v&8)?r1:r0);
   unsigned gate=(bits>>((v&7)*4+(unsigned(stack)&3)))&1;
   unsigned long long push=stack*2+(v&1);
   unsigned long long reduce=(stack>>2)*2+gate;
   stack=v>=32?push:reduce;
   depth+=v>=32?1:-1;
   invalid|=(unsigned(depth-1)>=64u)|(v>33u);
 }
 answer[i]=(!invalid&&depth==1)?(stack&1):255;
}
extern "C" int sw_stack(const Device* d,const uint8_t* w,const int* idx,int n,int B,uint8_t* out,cudaStream_t stream){
 if(!d||!w||!idx||!out||n<1||B<1||B>512)return -1;
 stackKernel<<<(B+31)/32,32,0,stream>>>(d,w,idx,n,B,out);
 return int(cudaGetLastError());
}

#pragma once
#include <stdint.h>
#include <math.h>
#include <stddef.h>
#ifdef __CUDACC__
#define HD __host__ __device__ inline
#else
#define HD inline
#endif
struct Word {uint16_t col,bits;};
struct Image {uint32_t h[16];uint16_t row[34];Word w[10819];};
static_assert(sizeof(Image)==43408 && offsetof(Image,w)==132);
struct Device {Image m;uint8_t lut[128];};
static_assert(sizeof(Device)==43536);
HD unsigned truth(int i){
 switch(i){case 25:case 28:return 14;case 26:return 9;case 27:return 3;case 30:return 0;case 31:return 15;default:return 8;}
}
HD int pop(int i){return (i&1)+((i>>1)&1)+((i>>2)&1)+((i>>3)&1);}
HD int ptr(int i){int p=10499;for(int j=0;j<i;j++)p+=8*pop(truth(j));return p;}
HD bool header(const Image& a){
 const uint32_t h[16]={0x50535753,1,43408,2048,4,256,512,8,32,4,10819,8192,8195,8451,10499,41};
 for(int j=0;j<16;j++)if(a.h[j]!=h[j])return false;
 for(int i=0;i<=32;i++)if(a.row[i]!=ptr(i))return false;
 return !a.row[33];
}
// Independent whitelist of coordinates and BF16 values. No pointers from the input.
HD bool exact(const Word& v,int j){
 if(j<8192)return v.col==j&&v.bits==0xbf00;
 if(j<8195)return v.col==6180&&v.bits==0xc280;
 if(j<8451)return v.col==4+(j-8195)/8&&v.bits==0x4300;
 if(j<10499){
   int k=(j-8451)%8;
   return k<4?(v.col==k/2&&v.bits==0x4180):(v.col==2+k%2&&v.bits==0x3f80);
 }
 int q=j-10499;
 for(int i=0;i<32;i++){
   int w=truth(i),n=pop(w);
   if(q<8*n){
      if(v.bits!=0x3d80)return false;
      int k=q%n;
      for(int u=0;u<4;u++)if(w>>u&1){if(k--==0)return v.col==4*(q/n)+u;}
      return false;
   }
   q-=8*n;
 }
 return false;
}
HD float cv(unsigned w){
#ifdef __CUDA_ARCH__
 return __uint_as_float(w<<16);
#else
 uint32_t z=w<<16;float f;__builtin_memcpy(&f,&z,4);return f;
#endif
}
HD float bf(float x){
#ifdef __CUDA_ARCH__
 unsigned b=__float_as_uint(x);
#else
 uint32_t b;__builtin_memcpy(&b,&x,4);
#endif
 return cv((b+32767+((b>>16)&1))>>16);
}
HD int down(const Image& a,int op,int e,int k){
 int p=a.row[op],n=(a.row[op+1]-p)/8;
 for(int j=p+e*n;j<p+(e+1)*n;j++)if(a.w[j].col==4*e+k)return a.w[j].bits;
 return 0;
}
// All 128 rows go through the actual projections before specialization.
HD int project(const Image& a,int op,int x,int y){
 float scale=1.0f/sqrtf(8.f/2048+1.e-6f);
 int pos[8]={6144+x,6146+y,6148+op,6180,6181,6182,6183,6184};
 for(int j:pos)if(bf((1+cv(a.w[j].bits))*scale)!=8)return -1;
 float u=bf(0.5f*8/4);
 for(int k=0;k<3;k++){
   float z=bf(cv(a.w[8192+k].bits)*8)/4;
   if(z!=-128||expf(z)!=0)return -2;
 }
 int n=0;
 for(int e=0;e<256;e++){
   Word r=a.w[8195+e];
   float z=bf(cv(r.bits)*(r.col==op+4?u:0));
   if(z!=(e/8==op?128:0))return -3;
   n+=z==128;
 }
 float p=bf(1.f/(n+(256-n)*expf(-128.f)));
 if(p!=.125f)return -4;
 float total=0;
 for(int j=0;j<8;j++){
   int f=8451+8*(8*op+j);float sum=0;
   for(int k=0;k<4;k++){
      Word v=a.w[f+k],b=a.w[f+4+k];
      float g=bf(cv(v.bits)*(v.col==x?u:0)),t=bf(cv(b.bits)*(b.col==2+y?u:0));
      float h=bf(bf(g/(1.f+expf(-g)))*t);
      if(h!=(2*x+y==k?16.f:0.f))return -5;
      sum+=h*cv(down(a,op,j,k));
   }
   total=bf(total+bf(p*bf(sum)));
 }
 return total==1?1:total==0?0:-6;
}
// After specialization, the gate and up projections are one-hot.
// Execute the eight remaining active paths in fixed expert order.
HD int direct(const Image& a,int op,int x,int y){
 int k=2*x+y;float z=0;
 for(int e=0;e<8;e++){
    int p=8451+8*(8*op+e);
    float act=cv(a.w[p+k].bits)*cv(a.w[p+4+k].bits);
    z+=act*cv(down(a,op,e,k))*.125f;
 }
 return int(z);
}
HD bool legal(const unsigned char* w,int len){
 int n=0;
 if(len<=0||len>8192)return false;
 for(int j=0;j<len;j++){
   unsigned v=w[j];
   if(v==32||v==33){if(++n>64)return false;}
   else if(v>=32||--n<1)return false;
 }
 return n==1;
}
template<bool fused> HD int scan(const Device& d,const uint8_t* w,int len){
 uint8_t stack[64];int n=0;
 for(int j=0;j<len;j++){
   int z=w[j];
   if(z>=32)stack[n++]=z-32;
   else {int b=stack[--n],a=stack[n-1];stack[n-1]=fused?d.lut[4*z+2*a+b]:direct(d.m,z,a,b);}
 }
 return stack[0];
}

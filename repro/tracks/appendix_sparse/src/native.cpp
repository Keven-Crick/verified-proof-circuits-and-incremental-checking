#include "core.hpp"
#include <cstring>
#include <vector>
#include <fstream>
#include <algorithm>
#include <iostream>
#include <chrono>
#include <stdexcept>
using namespace std;
extern "C" int host_load(Device *p,const void *data,size_t len){
 if(!p||!data||len!=sizeof(Image))return 1;
 Image a;memcpy(&a,data,len);
 if(!header(a))return 2;
 for(int i=0;i<10819;i++)if(!exact(a.w[i],i))return 3;
 uint8_t lut[128];
 for(int j=0;j<128;j++){
   int z=project(a,j/4,j/2%2,j%2);
   if(z<0||z!=direct(a,j/4,j/2%2,j%2))return 4;
   lut[j]=z;
 }
 memcpy(p,&a,len);memcpy(p->lut,lut,128);return 0;
}
extern "C" long long host_run(const Device *d,const uint8_t *w,const int *idx,int size,int B,uint8_t *out,int fused,int reps){
 if(!d||!w||!idx||!out||B<1||B>512||reps<1)return -1;
 for(int j=0;j<B;j++){
   int s=idx[j],t=idx[j+1];
   if(s<0||t<=s||t>size)return -2;
 }
 auto tic=chrono::steady_clock::now();
 for(int k=0;k<reps;k++){
   for(int j=0;j<B;j++){
    int s=idx[j],n=idx[j+1]-s-1;
    if(w[s+n]!=255||!legal(w+s,n))return -2;
    out[j]=fused?scan<true>(*d,w+s,n):scan<false>(*d,w+s,n);
   }
   asm volatile("":::"memory");
 }
 return chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now()-tic).count();
}
extern "C" int host_row(const Device *d,int op,int x,int y,uint16_t *row){
 if(!d||!row||unsigned(op)>31||unsigned(x)>1||unsigned(y)>1)return 1;
 memset(row,0,16384);auto *p=row+6144;
 p[x]=p[2+y]=p[4+op]=0x3f80;for(int i=36;i<41;i++)p[i]=0x3f80;
 p[41]=direct(d->m,op,x,y)?0x3f80:0;return 0;
}
#ifndef LIB
vector<uint8_t> readfile(string path){
 ifstream f(path,ios::binary);if(!f)throw runtime_error(path);
 return {istreambuf_iterator<char>(f),{}};
}
int main(){
 auto a=readfile("out/checker.swsp"),w=readfile("out/all.wire"),y=readfile("data/receipts/answers");
 Device d{};
 if(host_load(&d,a.data(),a.size()))return 2;
 auto old=d;
 auto corrupt=readfile("out/mutants");
 constexpr int slot=43416;
 if(corrupt.size()!=slot*192)return 3;
 for(int i=0;i<192;i++){
   auto p=corrupt.data()+slot*i;uint32_t n;memcpy(&n,p,4);
   int rc=host_load(&d,p+4,n);if(!rc||memcmp(&d,&old,sizeof d))return 4;
   cout<<rc;
 }
 cout<<"\n";
 int off=0,c=0;long long g=0;
 for(int j=0;j<int(w.size());j++)if(w[j]==255){
   int n=j-off;if(c>=int(y.size())||!legal(&w[off],n))return 5;
   if(scan<true>(d,&w[off],n)!=y[c]||scan<false>(d,&w[off],n)!=y[c])return 6;
   c++;g+=n/2;off=j+1;
 }
 if(c!=118283||off!=int(w.size()))return 7;
 cout<<"CPU PASS "<<c<<" "<<count(y.begin(),y.end(),1)<<" "<<g<<endl;
}
#endif

#pragma once
#include "power.hpp"
#include <cuda_runtime.h>
#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <cmath>
inline void ck(cudaError_t e){demand(e==cudaSuccess,cudaGetErrorString(e));}
constexpr int W=1536,COUNT=1650;
using Byte=unsigned char;
struct Packet {Byte b[W];};
struct Request {int port;Packet candidate;};
struct Decision {int calc,shape,policy,live;};
struct Net {short basis[3][51][W];};
struct Image {Packet pkg[50];};
static_assert(sizeof(Request)==1540&&sizeof(Image)==50*W);
template<class T>struct Gpu{
 T* p;size_t n;
 explicit Gpu(size_t count=1):n(count){ck(cudaMalloc(&p,n*sizeof(T)));ck(cudaMemset(p,0,n*sizeof(T)));}
 ~Gpu(){cudaFree(p);}
 void upload(const T* v){ck(cudaMemcpy(p,v,sizeof(T)*n,cudaMemcpyHostToDevice));}
 void read(T* v){ck(cudaMemcpy(v,p,sizeof(T)*n,cudaMemcpyDeviceToHost));}
 void file(std::string name){
   std::vector<T> v(n);std::ifstream f(name,std::ios::binary);
   f.read((char*)v.data(),sizeof(T)*n);demand(f.good()&&f.peek()==EOF,"transport size");upload(v.data());
 }
};
__device__ inline int rel(int z){return z>0?z:0;}
__device__ inline int l1(int d){return rel(d)+rel(-d);}
__device__ inline int hat(int x,int c){return rel(1-l1(x-c));}
// A compiled three-plane integer ReLU network. The selector layer is a bank of
// exact unit tents. One-hot products are evaluated by sparse gather.
__global__ void approve(const Net *net,const Image* policy,const Request* rq,Decision* ans,Packet* staged){
 int j=blockIdx.x,l=threadIdx.x;
 const auto& req=rq[j];auto v=req.candidate.b;
 int slot=req.port,i=v[5],a=v[6],b=v[7],sum=a+b;
 __shared__ int sel[3],err[2][128],pass;
 if(l<3)sel[l]=0;
 __syncthreads();
 if(l<=50){
    if(hat(sum,l))sel[0]=l;
    if(hat(a,l))sel[1]=l;
    int value=rel(a-255*(1-hat(sum,l)));
    if(value)sel[2]=value;
 }
 __syncthreads();
 int shape=0,pin=0;
 int s=sel[0],row=sel[1],prod=sel[2];
 for(int k=l;k<W;k+=128){
   int target=net->basis[0][s][k]+net->basis[1][row][k]+prod*net->basis[2][s][k];
   shape+=l1(int(v[k])-target);
   pin+=l1(int(v[k])-int(policy->pkg[slot-1].b[k]));
 }
 err[0][l]=shape;err[1][l]=pin;__syncthreads();
 for(int r=64;r;r/=2){if(l<r){err[0][l]+=err[0][l+r];err[1][l]+=err[1][l+r];}__syncthreads();}
 if(l==0){
    int arithmetic=l1(i-sum)+rel(i-50)+rel(1-i)+l1(v[9]-a)+l1(v[11]-b);
    pass=rel(1-arithmetic-err[0][0]-err[1][0]);
    ans[j]={arithmetic,err[0][0],err[1][0],pass};
 }
 __syncthreads();
 // No candidate bytes can enter the live image before this latch.
 for(int k=l;k<W;k+=128)staged[j].b[k]=Byte(rel(int(v[k])-255*(1-pass)));
}
__global__ void apply_port(Image* bank,const Packet* staged,int port,bool remove){
 for(int k=threadIdx.x;k<W;k+=blockDim.x)bank->pkg[port-1].b[k]=remove?0:staged[port-1].b[k];
}
__host__ __device__ inline int act(int n){return n>0?n:0;}
__host__ __device__ inline void capability(const Packet& packet,int x,int y,int& u,int& v){
 const auto w=packet.b+8;
 int h[3];for(int j=0;j<3;j++)h[j]=act(w[2*j]*x+w[2*j+1]*y);
 u=w[6]*h[0]+w[7]*h[1]+w[8]*h[2];
 v=w[9]*h[0]+w[10]*h[1]+w[11]*h[2];
}
inline void loadCertified(Gpu<Image>& bank,const std::string& tag){
 Gpu<Net> n;Gpu<Image> pin;Gpu<Request> req(COUNT);Gpu<Decision> decision(COUNT);Gpu<Packet> stage(COUNT);
 n.file("packs/grammar.i16");pin.file("packs/policy.u8");req.file("packs/trials.bin");
 std::vector<Request> q(COUNT);req.read(q.data());for(auto &r:q)demand(1<=r.port&&r.port<=50,"requested slot");
 long long t=ns();
 approve<<<COUNT,128>>>(n.p,pin.p,req.p,decision.p,stage.p);ck(cudaGetLastError());ck(cudaDeviceSynchronize());
 long long end=ns();
 Image orig{},image{},truth{};pin.read(&truth);
 // The device decides which packets are available, before any host verdict reads.
 for(int i=1;i<=50;i++)apply_port<<<1,128>>>(bank.p,stage.p,i,false);
 bank.read(&image);demand(!memcmp(&truth,&image,sizeof truth),"bank install");
 std::vector<Decision> d(COUNT);decision.read(d.data());std::vector<Packet> vv(COUNT);stage.read(vv.data());
 std::ofstream out("results/"+tag+".admit");
 Packet zero{};
 for(int j=0;j<COUNT;j++){
   auto a=d[j];out<<j<<" "<<a.calc<<" "<<a.shape<<" "<<a.policy<<" "<<a.live<<"\n";
   demand(!memcmp(&vv[j],a.live?&q[j].candidate:&zero,W),"latch");
 }
 std::cout<<"B "<<t<<" "<<end<<" "<<sizeof(Net)<<" "<<sizeof(Image)<<std::endl;
 // Actual install and inverse operations including full byte comparisons.
 for(int k:{1,10,50}){
    long long beg=ns();int tests=0;
    for(int perm=0;perm<6;perm++){
      ck(cudaMemset(bank.p,0,sizeof(Image)));Image ref{};
      for(int j=0;j<k;j++){
        int p=1+(perm==0?j:perm==1?k-1-j:(j*7+11*perm)%k);
        apply_port<<<1,128>>>(bank.p,stage.p,p,false);ref.pkg[p-1]=truth.pkg[p-1];
      }
      bank.read(&image);demand(!memcmp(&ref,&image,sizeof ref)&&!memcmp(&ref,&truth,k*W),"order");
      for(int j=k-1;j>=0;j--){
        int p=1+(perm==0?j:perm==1?k-1-j:(j*7+11*perm)%k);
        apply_port<<<1,128>>>(bank.p,stage.p,p,true);ref.pkg[p-1]=zero;
        bank.read(&image);demand(!memcmp(&ref,&image,sizeof ref),"inverse");tests++;
      }
      demand(!memcmp(&image,&orig,sizeof image),"clean");
    }
    std::cout<<"U "<<k<<" "<<tests<<" "<<(ns()-beg)<<std::endl;
 }
 for(int i=1;i<=50;i++)apply_port<<<1,128>>>(bank.p,stage.p,i,false);
 bank.read(&image);demand(!memcmp(&truth,&image,sizeof truth),"restore");
}

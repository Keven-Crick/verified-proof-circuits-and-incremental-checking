#include "gpu.cu"
#include <fstream>
#include <vector>
#include <iostream>
#include <cstring>
#include <string>
#include <algorithm>
using namespace std;
#define CHK(z) do{if(!(z)){cerr<<"failed line "<<__LINE__<<endl;return 7;}}while(0)
template<class T> struct Buffer {
 T* p;int n;
 Buffer(int c):n(c){if(cudaMalloc(&p,c*sizeof(T))!=cudaSuccess)throw 1;}
 ~Buffer(){cudaFree(p);}
 void put(const void* data){if(cudaMemcpy(p,data,n*sizeof(T),cudaMemcpyHostToDevice)!=cudaSuccess)throw 2;}
 vector<T> get(){vector<T> v(n);if(cudaMemcpy(v.data(),p,n*sizeof(T),cudaMemcpyDeviceToHost)!=cudaSuccess)throw 3;return v;}
};
vector<uint8_t> readbytes(string s){
 ifstream f(s,ios::binary);if(!f)throw 4;
 return {istreambuf_iterator<char>(f),{}};
}
int main(int argc,char**argv){
 bool brief=argc==2;
 auto m=readbytes("out/checker.swsp");CHK(m.size()==sizeof(Image));
 auto bad=readbytes("out/mutants");CHK(bad.size()==192*43416);
 Buffer<uint8_t> data(bad.size());data.put(bad.data());
 vector<unsigned> sizes(192);
 for(int i=0;i<192;i++)memcpy(&sizes[i],bad.data()+i*43416,4);
 Buffer<unsigned> len(192);len.put(sizes.data());
 Buffer<Device> d(192);Buffer<int> status(192);
 OK(cudaMemset(d.p,0x55,192*sizeof(Device)));
 CHK(!sw_load(data.p+4,43416,len.p,d.p,status.p,192,0));
 auto s=status.get();
 for(int i=0;i<192;i++){CHK(s[i]==(i<64?1:i<114?2:3));cout<<s[i];}
 cout<<endl;
 auto bytes=d.get();
 for(auto &v:bytes)for(unsigned j=0;j<sizeof v;j++)CHK(((uint8_t*)&v)[j]==0x55);
 sizes[0]=m.size();len.put(sizes.data());
 OK(cudaMemcpy(data.p,m.data(),m.size(),cudaMemcpyHostToDevice));
 CHK(!sw_load(data.p,43408,len.p,d.p,status.p,1,0));CHK(!status.get()[0]);
 auto image=d.get();CHK(!memcmp(&image[0],m.data(),m.size()));
 for(int i=0;i<128;i++)CHK(image[0].lut[i]==((truth(i/4)>>(i%4))&1));
 Buffer<unsigned short> h(128*8192);
 vector<unsigned short> v(128*8192);
 for(int j=0;j<128;j++){
   auto *p=v.data()+8192*j+6144;
   p[j/2%2]=p[2+j%2]=p[4+j/4]=0x3f80;
   for(int i=36;i<=40;i++)p[i]=0x3f80;
 }
 h.put(v.data());CHK(!sw_rows(d.p,h.p,status.p,128,0));
 auto got=h.get();s=status.get();
 for(int j=0;j<128;j++){
   CHK(!s[j]);v[j*8192+6185]=image[0].lut[j]*0x3f80;
 }
 CHK(v==got);for(int j=0;j<128;j++)v[j*8192+j]=1;
 h.put(v.data());CHK(!sw_rows(d.p,h.p,status.p,128,0));s=status.get();
 for(int j=0;j<128;j++)CHK(s[j]!=0);
 CHK(h.get()==v);
 auto wire=readbytes(brief?"data/panel.wire":"out/all.wire");
 auto ref=readbytes("data/receipts/answers");
 vector<int> ids(1);for(int j=0;j<wire.size();j++)if(wire[j]==255)ids.push_back(j+1);
 int N=ids.size()-1;CHK(N==(brief?121:118283));
 Buffer<int> idx(ids.size());idx.put(ids.data());
 Buffer<uint8_t> input(wire.size()),answers(N);input.put(wire.data());
 for(int f:{0,1}){
   for(int i=0;i<N;i+=512)CHK(!sw_run(d.p,input.p,idx.p+i,wire.size(),min(512,N-i),answers.p+i,f,0));
   auto out=answers.get();
   if(!brief){
     CHK(out==ref);
     ofstream file("results/gpu"+to_string(f)+".u8",ios::binary);file.write((char*)out.data(),out.size());CHK(file.good());
   }else{
     auto cmp=vector<uint8_t>();
     for(int i=0;i<N;i++)cmp.push_back(scan<false>(image[0],wire.data()+ids[i],ids[i+1]-ids[i]-1));
     CHK(out==cmp);
   }
   cout<<"GPU "<<f<<" PASS "<<N<<" "<<count(out.begin(),out.end(),1)<<endl;
 }
 for(int B:{1,8,32,128,512}){
    if(B>N)continue;
    CHK(!sw_run(d.p,input.p,idx.p,wire.size(),B,answers.p,1,0));
    OK(cudaDeviceSynchronize());
 }
 cout<<"validated 128 HC rows, 128 bad rows, 192 refused images"<<endl;
}

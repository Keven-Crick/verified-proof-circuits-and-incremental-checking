#include "net.cuh"
using namespace std;
// Every trial owns its own pin. Policy L1 is identically zero on this batch.
int main()try{
 Gpu<Net> n;n.file("packs/grammar.i16");Gpu<Image> self;Gpu<Request> req(50);
 Gpu<Decision> d(50);Gpu<Packet> stage(50);
 ifstream f("own/challenge.bin",ios::binary);
 for(int test=0;test<4;test++)for(int a=0;a<=50;a++){
   Image img{};Request x[50]{};Decision ans[50];Packet b[50],zero{};
   int len=51-max(1,a);
   f.read((char*)x,sizeof(Request)*len);demand(f.good(),"intervention size");
   for(int j=0;j<len;j++){
     int i=j+max(1,a);demand(x[j].port==i&&x[j].candidate.b[5]==i,"slot");
     img.pkg[i-1]=x[j].candidate;
   }
   req.upload(x);self.upload(&img);
   approve<<<len,128>>>(n.p,self.p,req.p,d.p,stage.p);ck(cudaGetLastError());d.read(ans);stage.read(b);
   for(int j=0;j<len;j++){
     auto r=ans[j];
     demand(!memcmp(&b[j],r.live?&x[j].candidate:&zero,W),"stage");
     cout<<test<<" "<<a<<" "<<x[j].port<<" "<<r.calc<<" "<<r.shape<<" "<<r.policy<<" "<<r.live<<"\n";
   }
 }
 demand(f.peek()==EOF,"trailing");
}catch(exception&e){cerr<<e.what()<<endl;return 3;}

#include "net.cuh"
using namespace std;
// Timed one-lane batch of supplied inference terms. No model reruns here.
struct Term{int p,claim;};
struct Row {int code,expected,actual,debt,n,x;};
template<bool full>
__global__ void replay(const Image* bank,const Term* tape,int g,int R,Row* out){
 int x=1,y=1,n=0;
 for(int j=0;j<R;j++){
   if(full){
     n=0;x=1;y=1;
     // Earlier receipts give the retained index set, not arithmetic results.
     for(int k=0;k<j;k++){
       if(out[k].code)continue;
       Term t=tape[k];
       int u,v;capability(bank->pkg[t.p-1],x,y,u,v);
       int good=rel(1-l1(u-t.claim)-l1(v-y)-l1(t.p-bank->pkg[t.p-1].b[5]));
       x+=good*(u-x);y+=good*(v-y);n+=good;
     }
   }
   Term t=tape[j];int u,v;capability(bank->pkg[t.p-1],x,y,u,v);
   int good=rel(1-l1(u-t.claim)-l1(v-y)-l1(t.p-bank->pkg[t.p-1].b[5]));
   x+=good*(u-x);y+=good*(v-y);n+=good;
   out[j]={8*(1-good),u,t.claim,g-x,n,x};
 }
}
int main()try{
 Power power("results/bench.power");
 Gpu<Image> bank;loadCertified(bank,"bench");
 for(string m:{"m","q"})for(int L:{10,50,200,1000}){
   string tag=m+to_string(L);
   ifstream in("own/"+tag+".bin",ios::binary);
   int h[4];in.read((char*)h,sizeof h);int R=h[1];
   demand(in.good()&&L==h[0]&&R>L&&R<=1050&&h[2]==1+51*L/2,"header");
   vector<Term> a(R);vector<Row> b(R),out(R);
   in.read((char*)a.data(),R*sizeof(Term));in.read((char*)b.data(),R*sizeof(Row));
   demand(in.good()&&in.peek()==EOF,"tape");
   for(auto t:a)demand(1<=t.p&&t.p<=50,"port");
   Gpu<Term> tape(R);tape.upload(a.data());Gpu<Row> r(R);
   auto run=[&](int mode){
    if(mode)replay<true><<<1,1>>>(bank.p,tape.p,h[2],R,r.p);
    else replay<false><<<1,1>>>(bank.p,tape.p,h[2],R,r.p);
    ck(cudaGetLastError());ck(cudaDeviceSynchronize());
   };
   auto verify=[&](){r.read(out.data());demand(!memcmp(out.data(),b.data(),R*sizeof(Row)),"prefix mismatch");};
   for(int mode:{0,1}){run(mode);verify();}
   for(int k=0;k<5;k++)for(int order:{0,1}){
     int mode=(k+order)%2;
     int reps=0;long long start=ns(),stop;
     do{run(mode);reps++;stop=ns();}while(stop-start<180000000);
     verify();
     cout<<"D "<<tag<<" "<<k<<" "<<mode<<" "<<reps<<" "<<start<<" "<<stop<<" "<<rss()<<" "<<sizeof(Image)+R*(sizeof(Row)+sizeof(Term))<<endl;
   }
 }
}catch(exception&e){cerr<<e.what()<<endl;return 3;}

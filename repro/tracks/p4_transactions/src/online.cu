#include "step.cuh"
// Full check has only a list of retained top-token IDs. No cached x, bound or port.
__global__ void fromRoot(const Image* weights,int* history,int token,int delta,int goal,int L,Receipt* out){
 int n=history[0];
 Cell s=point(0,1,1,goal,L);
 for(int j=1;j<=n+1;j++){
   int t=j<=n?history[j]:token;
   int p=s.lo+t%(s.hi-s.lo+1);const Packet& w=weights->pkg[p-1];
   int x,y;capability(w,s.x,s.y,x,y);
   int claim=s.x+p*s.y+(j>n?delta:0);
   int ok=rel(1-l1(claim-x)-l1(s.y-y)-l1(p-w.b[5])-l1((j-1)-s.n));
   Cell u=point(j,x,y,goal,L);
   if(j==n+1){
     if(ok){history[n+1]=token;history[0]=n+1;}
     *out={p,claim,8*(1-ok),x,claim,ok?u.remaining:s.remaining,n+ok,ok?x:s.x};
   }else if(!ok){
     *out={0,0,-1,0,0,0,0,0};return;
   }
   s=u;
 }
}
struct Attempt{int token,delta;Receipt expected;};
int main()try{
 Power sensor("results/online.power");
 Gpu<Image> w;loadCertified(w,"online");
 for(string m:{"q","m"})for(int L:{10,50,200,1000}){
   string tag=m+to_string(L);
   int R=L+(L==10?5:L==50?10:L==200?20:50),g=1+51*L/2;
   int count=m=="m"?33+L/32:1;
   Gpu<int> history(L+1);Gpu<Cell> s(count);Gpu<Lane> lane;Gpu<Receipt> out;
   vector<Attempt> fixed(R);
   ifstream f("own/"+tag+".steps",ios::binary);f.read((char*)fixed.data(),R*sizeof(Attempt));
   demand(f.good()&&f.peek()==EOF,"step count");
   auto run=[&](int full){
      if(full){ck(cudaMemset(history.p,0,sizeof(int)));}
      else{
        Lane t{s.p,0,m=="m"?1:0};lane.upload(&t);
        Cell root=point(0,1,1,g,L);
        ck(cudaMemcpy(s.p+(m=="m"?32:0),&root,sizeof root,cudaMemcpyHostToDevice));
      }
      for(auto &t:fixed){
        if(full)fromRoot<<<1,1>>>(w.p,history.p,t.token,t.delta,g,L,out.p);
        else stepPW<<<1,1>>>(w.p,lane.p,t.token,t.delta,out.p);
        Receipt got;out.read(&got);
        demand(!memcmp(&got,&t.expected,sizeof got),"stream discrepancy");
      }
   };
   run(0);run(1);
   for(int k=0;k<5;k++)for(int j:{0,1}){
     int mode=(k+j)%2,num=0;
     long long a=ns(),b;
     do{run(mode);b=ns();num++;}while(b-a<120000000);
     cout<<"S "<<tag<<" "<<k<<" "<<mode<<" "<<num<<" "<<a<<" "<<b<<" "<<rss()<<" "<<(mode?4*(L+1):count*32+16)<<endl;
   }
 }
}catch(exception&e){cerr<<e.what()<<endl;return 3;}

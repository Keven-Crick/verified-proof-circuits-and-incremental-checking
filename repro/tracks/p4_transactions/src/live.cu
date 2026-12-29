#include "backend.hpp"
#include "net.cuh"
struct Cell {int n,x,y,remaining,goal,L,lo,hi;};
struct Lane {Cell* slots;int depth;int tape;};
struct Receipt{int port,prediction,error,expected,actual,obligation,depth,x;};
__host__ __device__ Cell point(int n,int x,int y,int g,int L){
 int debt=g-x,r=L-n;
 return {n,x,y,debt,g,L,1+act(debt-50*(r-1)-1),50-act(50-(debt-r+1))};
}
__global__ void stepPW(const Image *weights,Lane* lane,int token,int error,Receipt *out){
 int n=lane->depth;
 // GDN companion uses a single gated update. Muse companion has a
 // 32-entry latest ring and one global checkpoint at each segment start.
 int index=lane->tape?(n%32==0?32+n/32:n%32):0;
 Cell s=lane->slots[index]; int p=s.lo+token%(s.hi-s.lo+1);
 const Packet& w=weights->pkg[p-1];int x,y;
 capability(w,s.x,s.y,x,y);
 int proposed=s.x+p*s.y+error;
 int discrepancy=l1(proposed-x)+l1(s.y-y)+l1(p-w.b[5])+l1(n-s.n);
 int ok=rel(1-discrepancy);
 Cell u=point(n+1,x,y,s.goal,s.L);
 if(lane->tape){
  // Append only on verified publication. An aborted step never destroys a ring cell.
  if(ok)lane->slots[(n+1)%32==0?32+(n+1)/32:(n+1)%32]=u;
 }else{
  // Integer residual update. Never round proof state through a floating layer.
  Cell old=s;
  lane->slots[0]={s.n+ok*(u.n-s.n),s.x+ok*(u.x-s.x),s.y+ok*(u.y-s.y),
    s.remaining+ok*(u.remaining-s.remaining),old.goal,old.L,s.lo+ok*(u.lo-s.lo),s.hi+ok*(u.hi-s.hi)};
 }
 lane->depth=n+ok;
 *out={p,proposed,8*(1-ok),x,proposed,ok?u.remaining:s.remaining,n+ok,ok?x:s.x};
}
int main(int argc,char** argv)try{
 demand(argc>=4,"model tag L...");
 string tag=argv[2];Power sensor("results/"+tag+".power");
 long long t0=ns();Model m(argv[1]);long long t1=ns();
 demand(m.meta.total_layers==(m.muse?52:40),"layers");
 Gpu<Image> bank;loadCertified(bank,tag);
 size_t freeBytes=0,tm=0;ck(cudaMemGetInfo(&freeBytes,&tm));
 cout<<"M "<<argv[1]<<" "<<m.meta.total_layers<<" "<<m.meta.total_experts<<" "<<m.meta.main_used_bytes<<" "<<m.cold<<" "<<m.before<<" "<<m.after<<" "<<m.fb<<" "<<m.fa<<" "<<t0<<" "<<t1<<" "<<rss()<<endl;
 for(int arg=3;arg<argc;arg++){
  int L=atoi(argv[arg]);demand(L==10||L==50||L==200||L==1000,"length");
  int B=L==10?5:L==50?10:L==200?20:50,goal=1+51*(L/2);
  size_t count=m.muse?32+1+L/32:1;
  Gpu<Cell> cells(count);Gpu<Lane> lane;Gpu<Receipt> result;
  Lane local{cells.p,0,m.muse?1:0};lane.upload(&local);
  Cell root=point(0,1,1,goal,L);
  ck(cudaMemcpy(cells.p+(m.muse?32:0),&root,sizeof root,cudaMemcpyHostToDevice));
  m.pos=0;GpuW2ForwardResult z{};int n=0,x=1;
  cout<<"P "<<L<<" "<<B<<" "<<goal<<" "<<count*sizeof(Cell)+sizeof(Lane)<<" "<<sizeof(Receipt)<<" "<<ns()<<endl;
  auto feed=[&](int id){
    long long a=ns();z=m.step(id);long long end=ns();
    demand(z.top_k_returned>=3,"logit candidates");
    cout<<"T "<<id<<" "<<z.top_token_ids[0]<<" "<<z.top_token_ids[1]<<" "<<z.top_token_ids[2]<<" "<<setprecision(9)<<z.top_token_logits[0]<<" "<<a<<" "<<end<<"\n";
  };
  auto tryOne=[&](int tok,int delta){
    long long a=ns();stepPW<<<1,1>>>(bank.p,lane.p,tok,delta,result.p);
    Receipt h;result.read(&h);long long end=ns();
    cout<<"A "<<tok<<" "<<delta<<" "<<h.port<<" "<<h.prediction<<" "<<h.error<<" "<<h.expected<<" "<<h.actual<<" "<<h.obligation<<" "<<h.depth<<" "<<h.x<<" "<<a<<" "<<end<<"\n";
    demand(h.error==(delta?8:0)&&h.depth==n+(!delta)&&h.x==(delta?x:x+h.port),"transition");
    n=h.depth;x=h.x;return h;
  };
  for(int d=1;d<=5;d++)feed((m.muse?28:15)+d);
  int pairs=L/2;
  for(int i=0;i<pairs;i++){
    bool challenge=((i+1)*B/pairs>i*B/pairs);
    auto first=tryOne(z.top_token_ids[0],0);
    auto second=tryOne(z.top_token_ids[1],challenge?1+z.top_token_ids[2]%7:0);
    if(second.error){
      // Only the failed child was discarded. The first child remains live.
      for(int h:{second.error,second.expected,second.actual,second.obligation})feed(100+h);
      second=tryOne(z.top_token_ids[0],0);
    }
    feed(1000+(first.port-1)*50+second.port-1);
  }
  demand(n==L&&x==goal&&m.pos==5+pairs+4*B,"goal");
  vector<Cell> tape(count);cells.read(tape.data());lane.read(&local);
  demand(local.depth==L,"depth");
  cout<<"E "<<m.pos<<" "<<x<<" "<<rss()<<" "<<ns()<<endl;
  for(size_t i=0;i<count;i++){auto c=tape[i];cout<<"C "<<i<<" "<<c.n<<" "<<c.x<<" "<<c.y<<" "<<c.remaining<<" "<<c.goal<<" "<<c.L<<" "<<c.lo<<" "<<c.hi<<"\n";}
  cout.flush();
 }
}catch(exception&e){cerr<<e.what()<<endl;return 3;}

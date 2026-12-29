// Independent packet parser and postorder emitter. No Lean tape is an input.
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
using Bytes=vector<unsigned char>;
static_assert(numeric_limits<float>::is_iec559 && numeric_limits<float>::digits==24);
void need(bool x){if(!x) throw runtime_error("bad image or execution invariant");}
struct Frame{};
void syntax(bool x){if(!x)throw Frame{};}
float bf(float x){
 need(isfinite(x));uint32_t u=bit_cast<uint32_t>(x);
 return bit_cast<float>((u+32767+((u>>16)&1))&0xffff0000u);
}
float upd(float s,int delta){
 // Post-activation BF16 pulse, exact zero log decay, one-hot key.
 float v=bf(ldexp(float(delta),-10));
 float err=v-s;
 float gain=err*0x1p-33f;
 return s+gain;
}
int readTick(float s){
 float measured=bf(s/16.f);
 float n=bf(measured/8.f*0x1p50f);
 need(n>=1&&n<=256&&n==trunc(n));return int(n)-1;
}
float store(float s,int target){
 int old=readTick(s);
 float y=upd(s,target-old);
 need(readTick(y)==target);return y;
}
int truth(int k,int a,int b){
 switch(k){
 case 25:case 28:return a||b;
 case 26:return a==b;
 case 27:return !a;
 case 30:return 0;
 case 31:return 1;
 default:return a&&b;
 }
}
struct Image{
 array<array<int,4>,32> rom{};
 int cap,limit;
 explicit Image(const string&file,int profile){
  ifstream f(file,ios::binary);need(f.good());
  Bytes u((istreambuf_iterator<char>(f)),{});
  need(u.size()==845&&u[0]=='P'&&u[1]=='W'&&u[2]=='7'&&u[3]==1&&u[4]==(profile?15:4));
  auto word=[&](int i){return int(u.at(5+2*i))+(int(u.at(6+2*i))<<8);};
  auto fp=[&](int i){return bit_cast<float>(uint32_t(word(i))<<16);};
  V header={2048,4,32,8,30,127,124,33,43,0,0,0,16256,15872,17152,17536,16,8,511,15748};
  for(int j=0;j<20;++j)need(header[j]==word(j));
  limit=word(18);cap=word(19);
  constexpr float e2[8]={0,.5f,1,1.5f,2,3,4,6};
  for(int o=0;o<32;++o){
   int j=20+o*8,p=557+o*9;
   need(fp(j+4)==16&&fp(j+5)==1&&fp(j+6)==fp(14)&&fp(j+7)==-.5f);
   int s=u.at(p+8);need(s==16);
   float sc=ldexp(8.f+(s%8),s/8-10);
   for(int k=0;k<16;++k){
    int nib=(u[p+k/2]>>(4*(k%2)))&15;
    int want=k<4?truth(o,k/2,k%2):0;
    need(nib==4*want);
    if(k<4){
     float w=e2[nib]*sc;
     need(word(j+k)==(want?15744:0)&&fp(j+k)==w);
     float feature=bf(fp(j+4)*fp(j+5));
     float r=0;
     for(int expert=0;expert<8;++expert)
      r=bf(r+bf(fp(13)*bf(feature*w)));
     need(r==0||r==1);rom[o][k]=int(r);
    }
   }
  }
 }
};
struct Cursor{
 const V&xs;
 size_t at,end;
 int take(int bound=1000000){syntax(at<end);int v=xs.at(at++);syntax(v>=0&&v<bound);return v;}
 V clause(){int n=take(257);V c;while(n--)c.push_back(take(32));return c;}
};
struct Ty{
 int k;
 vector<Ty> sub;
 explicit Ty(int x):k(x){}
 Ty(Ty a,Ty b):k(16),sub{move(a),move(b)}{}
};
Ty typeOf(Cursor&r){
 int x=r.take(292);
 if(x!=16)return Ty(x);
 auto a=typeOf(r);auto b=typeOf(r);
 return Ty(move(a),move(b));
}
struct Term{
 int k;
 Ty a;
 vector<Term> sub;
 explicit Term(int x):k(x),a(0){}
};
Term parseTerm(Cursor&r){
 int x=r.take(4423);Term p(x);
 if(x==259)r.take(256);
 if(x==257)p.a=typeOf(r);
 int n=(x==257||(x>=295&&x<4391))?2:((x==256||(x>=262&&x<279)||x>=4407)?1:0);
 while(n--)p.sub.push_back(parseTerm(r));
 return p;
}
struct Hint{int i,l;};
struct Proof{
 int op,id;
 V clause;
 vector<Hint> hs;
};
struct Circuit{
 V tape;
 void gate(int n){tape.push_back(n);}
 void raw(bool v){gate(32+v);}
 void yes(int n){raw(true);gate(n);}
 void same(int i,int j){
  for(int k=0;k<4;++k){
   raw((i>>k)&1);raw((j>>k)&1);gate(26);
   if(k%2)gate(24);
  }
  gate(24);
 }
 void eq(int x,int y){same(x/2,y/2);raw(x%2);raw(y%2);gate(26);gate(24);}
 void hit(int p,const V&c){
  for(int x:c)eq(p,x);
  raw(false);for(size_t i=0;i<c.size();++i)gate(28);
 }
 void subset(const V&a,const V&b){
  for(int x:b)hit(x,a);
  raw(true);for(size_t i=0;i<b.size();++i)gate(29);
 }
 void rup(const map<int,V>&db,V a,const vector<Hint>&h){
  int tail=0;
  for(auto [i,p]:h){
   auto it=db.find(i);
   if(it==db.end()){raw(false);break;}
   if(p<0){subset(a,it->second);yes(19);break;}
   hit(p,it->second);
   a.insert(a.begin(),p);subset(a,it->second);gate(24);
   a[0]^=1;++tail;
  }
  while(tail--)gate(18);
 }
 void lrat(Cursor&r){
  syntax(r.take()==248040&&r.take()==1);
  int n=r.take(4097);map<int,V> db;
  for(int i=0;i<n;++i)db[i]=r.clause();
  vector<Proof> proof;
  for(;;){
   int op=r.take(3);Proof p{op,op?r.take(4096):0,{},{}};
   if(op==1)p.clause=r.clause();
   if(op!=2)for(;;){
    int v=r.take(135168);
    if(v>=131072){p.hs.push_back({v-131072,-1});break;}
    p.hs.push_back({v/32,v%32});
   }
   proof.push_back(move(p));if(!op)break;
  }
  syntax(r.at==r.end);
  V tail;
  for(const auto&p:proof){
   if(p.op==2){
    if(!db.erase(p.id)){raw(false);break;}
    raw(true);tail.push_back(21);
   }else{
    rup(db,p.clause,p.hs);
    if(!p.op){yes(22);break;}
    db[p.id]=p.clause;tail.push_back(20);
   }
  }
  for(auto i=tail.rbegin();i!=tail.rend();++i)gate(*i);
 }
 void eqT(const Ty&a,const Ty&b){
  int i=a.k,j=b.k;
  if(i<16&&j<16){same(i,j);yes(0);}
  else if(i==16&&j==16){eqT(a.sub[0],b.sub[0]);eqT(a.sub[1],b.sub[1]);gate(1);}
  else if(i>=18&&i<274&&j>=18&&j<274){
   same((i-18)/16,(j-18)/16);same((i-18)%16,(j-18)%16);gate(2);
  }
  else if(i>=274&&i<290&&j>=274&&j<290)same(i-274,j-274);
  else {raw(true);raw(true);gate((i==j&&(i==17||i>=290))?31:30);}
 }
 void typecheck(vector<Ty>&g,const Term&x,const Ty&t){
  int i=x.k;
  if(i<256){
   if(size_t(i)>=g.size())raw(false);
   else{eqT(g[g.size()-i-1],t);yes(5);}
  }else if(i==256){
   if(t.k!=16)raw(false);
   else{g.push_back(t.sub[0]);typecheck(g,x.sub[0],t.sub[1]);g.pop_back();yes(6);}
  }else if(i==257){
   typecheck(g,x.sub[0],Ty(x.a,t));typecheck(g,x.sub[1],x.a);gate(7);
  }else if(i<262){
   const int m[]={291,290,291,17};const int ops[]={16,17,8,9};
   eqT(Ty(m[i-258]),t);yes(ops[i-258]);
  }else if(i==262){eqT(Ty(17),t);typecheck(g,x.sub[0],Ty(17));gate(10);}
  else if(i<279){eqT(Ty(18+17*(i-263)),t);typecheck(g,x.sub[0],Ty(18));gate(11);}
  else if(i<295){eqT(Ty(18+17*(i-279)),t);yes(12);}
  else if(i<4391){
   int a=(i-295)/256,b=((i-295)/16)%16,c=(i-295)%16;
   eqT(Ty(18+16*c+b),t);typecheck(g,x.sub[0],Ty(18+16*a+b));
   typecheck(g,x.sub[1],Ty(18+16*c+a));gate(24);gate(13);
  }else if(i<4407){eqT(Ty(18+17*(i-4391)),t);yes(15);}
  else {eqT(Ty(274+i-4407),t);typecheck(g,x.sub[0],Ty(18+17*(i-4407)));gate(14);}
 }
 void dtt(Cursor&r){
  syntax(r.take()==248040&&r.take()==0);
  auto t=typeOf(r);auto p=parseTerm(r);
  syntax(r.at==r.end);vector<Ty> g;typecheck(g,p,t);
 }
};
struct Result{int v,seen;uint32_t n;};
struct Head{
 array<array<float,128>,128> a{};
 Head(){for(int i=0;i<127;++i){a[i][0]=a[i][1]=1024;for(int j=4;j<128;++j)a[i][j]=0x1p-43f;}}
 float&slot(int i){need(i>=0&&i<15748);return a[i/124][4+i%124];}
 void auditReadout(){
  // Physical paired query with a blank partner. Exercise every slot and
  // both ballast columns, then restore the shifted-zero cache.
  for(int j=0;j<15748;++j)slot(j)=store(slot(j),j%256);
  for(int i=0;i<127;++i){
   array<float,128> v{};
   float sum=0;
   for(int j=0;j<128;++j){
    v[j]=bf((a[i][j]+a[127][j])/16.f);
    sum+=v[j]*v[j];
   }
   float norm=sqrtf(sum/128.f+1.e-6f);
   need(norm==8);
   for(int j=4;j<128;++j){
    int k=i*124+j-4;
    need(bf(bf(v[j]/norm)*0x1p50f)==(k%256)+1);
    slot(k)=store(slot(k),0);
   }
  }
 }
 Result exec(const Image&w,const V&t,int err,bool commit){
  uint32_t n=t.size();
  if(n>uint32_t(w.cap)||err>w.limit)return {2,0,n};
  int sp=0;
  for(int k:t){
   if(k>=32){slot(sp)=store(slot(sp),(k-32)*255);++sp;}
   else{
    need(sp>=2);
    int x=readTick(slot(sp-2)),y=readTick(slot(sp-1));
    int v=w.rom.at(k).at(2*(x==255)+(y==255));
    slot(sp-2)=store(slot(sp-2),255*v);
    slot(sp-1)=store(slot(sp-1),0);--sp;
   }
  }
  need(sp==1);int seen=readTick(slot(0));slot(0)=store(slot(0),0);
  bool ok=abs((seen==255?0:1024)-err)<=512;
  return {commit?(ok?0:1):3,seen,n};
 }
};
int main(int argc,char**argv){
 try{
  need(fegetround()==FE_TONEAREST&&argc==5);
  Image q(argv[1],0),m(argv[2],1);
  Head h;
  h.auditReadout();
  for(int x=0;x<256;++x)for(int y=0;y<256;++y){
   float a=ldexp(float(x+1),-43);float v=store(a,y);
   need(v==ldexp(float(y+1),-43));
  }
  ifstream src(argv[3]);ofstream out(argv[4],ios::binary);
  need(src.good()&&out.good());string s;int lines=0;uint64_t ticks=0;
  while(getline(src,s)){
   istringstream ss(s);V a;string word;
   while(ss>>word){
    int u=0;
    auto [ptr,ec]=from_chars(word.data(),word.data()+word.size(),u);
    need(ec==errc()&&ptr==word.data()+word.size()&&word[0]!='-'&&u>=0);
    a.push_back(u);
   }
   need(ss.eof());
   Result v{4,0,0};int prof=!a.empty()&&a[0]==1;
   try{
    syntax(a.size()>=4&&a.size()<=260&&a[0]<2&&a[2]<2&&size_t(a[3])<=a.size()-4);
    size_t cut=4+size_t(a[3]);Cursor l{a,4,cut},d{a,cut,a.size()};
    Circuit c;c.lrat(l);c.dtt(d);c.gate(24);
    v=h.exec(prof?m:q,c.tape,a[1],a[2]);
   }catch(Frame&){}
   out.put(char(v.v));out.put(char(v.seen));out.put(char(v.v==0?255:73));out.put(char(prof));
   for(int j=0;j<4;++j)out.put(char(v.n>>(8*j)));
   ticks+=v.n;++lines;
  }
  out.flush();need(out.good()&&src.eof());cout<<"packets "<<lines<<" tokens "<<ticks<<" byte-transitions 65536 slots 15748\n";
 }catch(const exception&e){cerr<<e.what()<<'\n';return 2;}
}

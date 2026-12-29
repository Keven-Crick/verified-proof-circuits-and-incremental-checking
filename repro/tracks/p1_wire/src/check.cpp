// Clean implementation of PW-KERNEL-ABI v1. Own tree representation and parser.
#include <array>
#include <vector>
#include <memory>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <cstdint>
#include <algorithm>
using namespace std;
using B=vector<uint8_t>;
struct V {char tag; int code,step;};
[[noreturn]] static void inc(int k){throw V{'I',k,0};}
struct Node;
using E=shared_ptr<const Node>;
struct Node {int op, val, n;vector<E> args;};
E mk(int o,vector<E> xs={},int v=0){
  int n=1;for(auto &x:xs)n=min(4097,n+x->n);
  return make_shared<Node>(Node{o,v,n,move(xs)});
}
E get(const E &x,int k){return x->args.at(k);}
E sortE(int u){return mk(0,{},u);}
E var(int i){return mk(1,{},i);}
E pi(E a,E b){return mk(2,{a,b});}
E ap(E a,E b){return mk(4,{a,b});}
E nat=mk(5),zero=mk(6);
E suc(E x){return mk(7,{x});}
E eq(E a,E x,E y){return mk(9,{a,x,y});}
bool same(const E &x,const E &y){
 if(x==y)return true;
 if(x->op!=y->op||x->val!=y->val||x->n!=y->n)return false;
 for(size_t i=0;i<x->args.size();++i)if(!same(x->args[i],y->args[i]))return false;
 return true;
}
// Null replacement shifts free variables, non-null removes one binder.
E walk(const E &x,int c,int d,const E &rep={}){
 if(x->op==1){
   if(x->val<c)return x;
   if(!rep)return var(x->val+d);
   return x->val==c?walk(rep,0,c):var(x->val-1);
 }
 if(x->args.empty())return x;
 vector<E> a;int i=0;
 for(auto &child:x->args){
    a.push_back(walk(child,c+((x->op==2||x->op==3)&&i==1),d,rep));++i;
 }
 return mk(x->op,move(a));
}
struct Page {int fuel,pos;E ty,body;};
struct Check {
 vector<Page> env;
 vector<E> ctx;
 int left=0,at=0;
 [[noreturn]] void bad(int k)const{throw V{'R',k,at};}
 void tick(int n,const E &x){
    if(n<=0)inc(1);
    if(!left)inc(2);
    if(x->n>4096)inc(3);
    --left;
 }
 void parse(const B &b){
    if(b.empty())bad(20);
    if(b.size()>32768)inc(5);
    int size=int(b.size()),start=0;
    constexpr int ar[]={0,0,2,2,2,0,0,1,4,3,2,5,0,2};
    for(int page=0;page<16;++page){
       at=256*page;
       if(start+8>size)bad(20);
       if(b[start]!=14||b[start+1]!=87)bad(21);
       if(b[start+2]!=1)inc(4);
       int n=b[start+3],end=b[start+4];
       if(!n||n>96)inc(1);
       if(end<3||b[start+5]||b[start+6]||b[start+7])bad(21);
       if(start+8*(end+1)>size)bad(20);
       vector<int> stk;
       array<E,256> memory{};
       for(int j=1;j<=end;++j){
          at=256*page+j;
          int p=start+j*8,o=b[p],v=b[p+1];
          if(o==254)bad(23);
          if(o>13)inc(4);
          if((o==13)!=(j==end))bad(22);
          if((v&&o!=0&&o!=1&&o!=12)||b[p+7])bad(24);
          int k=ar[o],top=int(stk.size())-k;
          if(top<0)bad(25);
          vector<E> children;
          for(int i=0;i<5;++i){
            int l=b[p+2+i];
            if(i<k){
              if(!l||l>=j)bad(26);
              if(l!=stk[top+i])bad(27);
              children.push_back(memory[l]);
            }else if(l)bad(24);
          }
          if(o==13){
            if(top)bad(25);
            env.push_back({n,at,children[0],children[1]});
          }else{
            memory[j]=mk(o,move(children),v);stk.resize(top);stk.push_back(j);
          }
       }
       start+=8*(end+1);
       if(start==size)return;
    }
    inc(5);
 }
 int visible=0;
 const Page &lookup(int j){if(j>=visible)bad(2);return env.at(j);}
 E wh(int n,E e){
    for(;;){
      tick(n,e);--n;
      int k=e->op;
      if(k==12){e=lookup(e->val).body;continue;}
      if(k!=4&&k!=8&&k!=11)return e;
      auto a=e->args;
      int major=k==4?0:3;
      auto r=wh(n,a[major]);a[major]=r;
      if(k==4&&r->op==3)e=walk(get(r,1),0,0,a[1]);
      else if(k==8&&r->op==6)e=a[1];
      else if(k==8&&r->op==7){
         a[3]=get(r,0); e=ap(ap(a[2],a[3]),mk(8,a));
      }else if(k==11&&r->op==10)e=a[4];
      else return mk(k,move(a));
    }
 }
 E nf(int n,E e){
    auto r=wh(n,e);if(r->args.empty())return r;
    auto a=r->args;
    for(auto &v:a)v=nf(n-1,v);
    auto x=mk(r->op,move(a));if(x->n>4096)inc(3);return x;
 }
 void conv(int n,E a,E b,int code){
   if(same(a,b))return;
   auto l=nf(n,a);auto r=nf(n,b);
   if(!same(l,r))bad(code);
 }
 int univ(int n,E x){
   auto t=wh(n,x);if(t->op!=0)bad(3);return t->val;
 }
 E arrow(int n,E x){
   auto t=wh(n,x);if(t->op!=2)bad(4);return t;
 }
 E type(int n,E x){
    tick(n,x);--n;
    int i=x->val;
    auto &a=x->args;
    auto want=[&](int k,E ty,int code){conv(n,type(n,a[k]),ty,code);};
    switch(x->op){
    case 0: if(i>2)bad(5);return sortE(i+1);
    case 1: if(i>=int(ctx.size()))bad(1);
        return walk(ctx[ctx.size()-i-1],0,i+1);
    case 2:case 3:{
        int u=univ(n,type(n,a[0]));ctx.push_back(a[0]);
        auto b=type(n,a[1]);ctx.pop_back();
        if(x->op==3)return pi(a[0],b);
        int v=univ(n,b);return sortE(v?max(u,v):0);}
    case 4:{
        auto f=arrow(n,type(n,a[0]));want(1,get(f,0),6);
        return walk(get(f,1),0,0,a[1]);}
    case 5:return sortE(1);
    case 6:return nat;
    case 7:want(0,nat,7);return nat;
    case 8:{
        auto p=a[0],t=arrow(n,type(n,p));
        conv(n,get(t,0),nat,8);univ(n,get(t,1));
        want(1,ap(p,zero),9);
        want(2,pi(nat,pi(ap(walk(p,0,1),var(0)),ap(walk(p,0,2),suc(var(1))))),10);
        want(3,nat,11);return ap(p,a[3]);}
    case 9:univ(n,type(n,a[0]));want(1,a[0],12);want(2,a[0],12);return sortE(0);
    case 10:univ(n,type(n,a[0]));want(1,a[0],13);return eq(a[0],a[1],a[1]);
    case 11:{
        auto p=a[0],t=arrow(n,type(n,p)),d=get(t,0);univ(n,get(t,1));
        want(1,d,14);want(2,d,14);want(3,eq(d,a[1],a[2]),15);
        want(4,ap(p,a[1]),16);return ap(p,a[2]);}
    case 12:return lookup(i).ty;
    default:throw logic_error("unreachable opcode");
    }
 }
 V run(const B &b){
   try{
     parse(b);
     for(auto &p:env){
       at=p.pos;left=100000;
       univ(p.fuel,type(p.fuel,p.ty));
       conv(p.fuel,type(p.fuel,p.body),p.ty,17);++visible;
     }
     return {'A',0,0};
   }catch(V out){return out;}
 }
};
using Clause=vector<int>;
struct Action {bool del; int id; Clause c, hints;};
V sat(const B& b){
 auto bad=[](int e){throw V{'R',e,0};};
 auto u=[&](size_t i){return b[i]+256*b[i+1];};
 if(b.size()<8||b[0]!=15||b[1]!=87||u(2)!=1)bad(42);
 int n=u(4),m=u(6);
 if(n>2048||m>2048)inc(6);
 vector<Clause> db;
 vector<Action> proof;
 size_t p=8;
 for(int i=0;i<n+m;i++){
   if(p+8>b.size())bad(43);
   int op=b[p],width=u(p+2),h=u(p+4);
   if(b[p+1]||u(p+6))bad(44);
   p+=8;
   if(i>=n && op==20 && !h){
     proof.push_back({true,width,{},{}});continue;
   }
   if(i<n ? (op!=16||h) : op!=17)bad(44);
   if(width>32||h>256)inc(6);
   if(p+8*(width+h)>b.size())bad(43);
   Clause c,hs;
   for(int j=0;j<width+h;j++,p+=8){
     if(u(p+4)||u(p+6))bad(44);
     if(j<width){
       if(b[p]!=18||b[p+1]>1)bad(44);
       c.push_back((u(p+2)+1)*(b[p+1]?1:-1));
     }else{
       if(b[p]!=19||b[p+1])bad(44);
       hs.push_back(u(p+2));
     }
   }
   if(i<n)db.push_back(move(c));
   else proof.push_back({false,0,move(c),move(hs)});
 }
 if(p!=b.size())bad(45);
 vector<bool> active(n,true);
 auto live=[&](size_t id){return id<active.size()&&active[id];};
 int k=0;
 for(auto &s:proof){
   if(s.del){
     if(!live(s.id))return {'R',31,k};
     active[s.id]=false;
   }else{
     auto trail=s.c;
     bool conflict=false;
     for(int id:s.hints){
       if(!live(id)||conflict)return {'R',30,k};
       int unit=0;
       for(int l:db[id]){
         if(find(trail.begin(),trail.end(),l)!=trail.end())continue;
         if(unit)return {'R',30,k};
         unit=l;
       }
       if(unit)trail.push_back(-unit);
       else conflict=true;
     }
     if(!conflict)return {'R',30,k};
     if(s.c.empty())return k+1==m ? V{'A',0,0} : V{'R',33,k};
     db.push_back(move(s.c));active.push_back(true);
   }
   ++k;
 }
 return {'R',32,k};
}
V wire(const B &a){
 try{
   if(a.size()>124*65536)inc(7);
   if(a.empty()||a.size()%124)return {'R',40,0};
   B b;
   for(size_t p=0;p<a.size();p+=124){
     int n=a[p];
     if(!n||n>15||(n<15&&p+124!=a.size())||a[p+1]||a[p+2]||a[p+3])return {'R',41,0};
     size_t end=p+4+8*n;
     for(size_t j=end;j<p+124;j++)if(a[j])return {'R',41,0};
     b.insert(b.end(),a.begin()+p+4,a.begin()+end);
   }
   return b.front()==15?sat(b):Check().run(b);
 }catch(V out){return out;}
}
int main(int argc,char **argv){
 if(argc!=2)return 2;
 ifstream fin(argv[1],ios::binary);
 if(!fin)return 2;
 while(fin.peek()!=EOF){
    uint8_t len[4];
    if(!fin.read(reinterpret_cast<char*>(len),4))return 3;
    size_t n=0;for(int i=3;i>=0;--i)n=n*256+len[i];
    if(n>1<<24)return 3;
    B bytes(n);
    if(n&&!fin.read(reinterpret_cast<char*>(bytes.data()),n))return 3;
    auto v=wire(bytes);
    cout<<v.tag<<" "<<v.code<<" "<<v.step<<"\n";
 }
 return !fin.eof()||!cout;
}

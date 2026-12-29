// Standalone RV32IM Linux, little endian. Header L,R,goal,visits; R terms.
typedef unsigned long long u64;
static int call(int id,int a,int b,int c){
 register int a0 asm("a0")=a,a1 asm("a1")=b,a2 asm("a2")=c,a7 asm("a7")=id;
 asm volatile("ecall":"+r"(a0):"r"(a1),"r"(a2),"r"(a7):"memory");
 return a0;
}
__attribute__((noreturn)) static void done(int k){call(93,k,0,0);__builtin_unreachable();}
static void io(int wr,void *buf,int n){
 while(n){int b=call(63+wr,wr,(int)buf,n);if(b<=0)done(11);n-=b;buf=(char*)buf+b;}
}
static u64 clockns(void){
 u64 t[2];if(call(403,1,(int)t,0))done(12);return t[0]*1000000000ULL+t[1];
}
static int head[6],tape[1050][2];
static volatile int rows[1050][6];
__attribute__((noinline)) static void check(int count,int g,int full){
 int n=0,x=1;
 for(int j=0;j<count;j++){
  if(full){
    n=0;x=1;
    for(int i=0;i<j;i++)if(!rows[i][0]){
      int v=x+tape[i][0];
      if(v!=tape[i][1])done(14);
      n++;x=v;
    }
  }
  int v=x+tape[j][0],claim=tape[j][1],ok=claim==v;
  if(ok){n++;x=v;}
  rows[j][0]=ok?0:8;rows[j][1]=v;rows[j][2]=claim;
  rows[j][3]=g-x;rows[j][4]=n;rows[j][5]=x;
 }
 if(n!=head[0]||x!=g)done(15);
}
void _start(void){
 io(0,head,sizeof head);
 int L=head[0],N=head[1],g=head[2],mode=head[4],reps=head[5];
 if(L<1||L>1000||N<L||N>1050||g!=1+51*L/2||mode<0||mode>1||reps<1||reps>100000)done(13);
 io(0,tape,8*N);
 for(int i=0;i<N;i++)if(tape[i][0]<1||tape[i][0]>50)done(16);
 check(N,g,mode);
 u64 start=clockns();
 for(int i=0;i<reps;i++)check(N,g,mode);
 u64 time=clockns()-start;
 io(1,&time,8);io(1,(void*)rows,24*N);done(0);
}

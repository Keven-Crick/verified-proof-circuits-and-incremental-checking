/* RV32IM, freestanding Linux. Same postfix interface. No neural ops. */
typedef unsigned long long U;
typedef unsigned char byte;
static int call(int id,int a,int b,int c){
 register int a0 asm("a0")=a,a1 asm("a1")=b,a2 asm("a2")=c,a7 asm("a7")=id;
 asm volatile("ecall":"+r"(a0):"r"(a1),"r"(a2),"r"(a7):"memory");
 return a0;
}
__attribute__((noreturn)) static void quit(int k){call(93,k,0,0);__builtin_unreachable();}
static void io(int wr,void *buf,int n){
 while(n){int b=call(63+wr,wr,(int)buf,n);if(b<=0)quit(11);n-=b;buf=(char*)buf+b;}
}
static U clockns(void){
 U t[2];if(call(403,1,(int)t,0))quit(12);return t[0]*1000000000ULL+t[1];
}
static const byte mask[]={8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,14,9,3,14,8,0,15};
static byte wires[4194304];static volatile byte answer[512];
__attribute__((noinline)) static void run(int size,int count){
 byte st[64];int n=0,c=0;
 for(int j=0;j<size;j++){
    int v=wires[j];
    if(v==255){
      if(n!=1||c>=count)quit(21);
      answer[c++]=st[0];n=0;
    }else if(v==32||v==33){
      if(n>=64)quit(22);
      st[n++]=v-32;
    }else{
      if(n<2||v>31)quit(23);
      int b=st[--n],a=st[n-1];
      st[n-1]=(mask[v]>>(2*a+b))&1;
    }
 }
 if(n||c!=count)quit(24);
}
void _start(void){
 for(;;){
    int h[3];io(0,h,12);int B=h[0],size=h[1],reps=h[2];
    if(!B)quit(0);
    if(B<0||B>512||size<1||size>4194304||reps<1||reps>50000)quit(13);
    io(0,wires,size);run(size,B);
    U t=clockns();for(int i=0;i<reps;i++)run(size,B);t=clockns()-t;
    io(1,&t,8);io(1,(void*)answer,B);
 }
}

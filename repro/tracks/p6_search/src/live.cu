// PW6. All proof comparisons and status outputs are in pw_head's device graph.
#include <cuda_runtime.h>
#include <algorithm>
#include <cstring>
#include "gpu_backend_v1.h"
#include "pack_loader.h"
#include "pack_tokenizer.h"
#include "tok.inc"
#include <fstream>
#include <iomanip>
#include <iostream>
#include <cmath>
#include <chrono>
#include <string>
#include <cstdlib>
#include <vector>
#include <array>
extern "C" {
GpuBackendStatus gpu_backend_v1_create(const GpuBackendConfig*,GpuBackend**);
GpuBackendStatus gpu_backend_v1_load_model(GpuBackend*,const char*,GpuW2LoadSummary*);
void gpu_backend_v1_destroy(GpuBackend*);
int pw_forward(GpuBackend*,const int*,unsigned,unsigned);
}
#define ENSURE(b) do{if(!(b)){fprintf(stderr,"PW6 guard %d: %s\n",__LINE__,#b);exit(21);}}while(0)
#define CU(x) do{auto rc=(x);if(rc!=cudaSuccess){fprintf(stderr,"cuda %d: %s\n",__LINE__,cudaGetErrorString(rc));exit(22);}}while(0)
#include <nvml.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
static nvmlDevice_t gpu;
static FILE *rx,*tx,*meter;
static pid_t child=-1;
static char task[4];
static long long elapsedTool=0;
static long long ns(){
    return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
static void openOracle(){
    int up[2],down[2];ENSURE(!pipe(up)&&!pipe(down));
    child=fork();ENSURE(child>=0);
    if(!child){
        dup2(up[0],0);dup2(down[1],1);
        close(up[0]);close(up[1]);close(down[0]);close(down[1]);
        execlp("lean","lean","-DElab.async=false","--run","lean/Oracle.lean",(char*)nullptr);
        _exit(31);
    }
    close(up[0]);close(down[1]);
    rx=fdopen(down[0],"r");tx=fdopen(up[1],"w");ENSURE(rx&&tx);
    char ready[16];ENSURE(fscanf(rx,"%15s",ready)==1&&!strcmp(ready,"READY"));
}
static void sample(const char* id,int stage){
    unsigned mw=0;long long t=ns();
    int rc=nvmlDeviceGetPowerUsage(gpu,&mw);
    nvmlFieldValue_t f{};f.fieldId=NVML_FI_DEV_POWER_INSTANT;
    int instant=-1;
    if(nvmlDeviceGetFieldValues(gpu,1,&f)==NVML_SUCCESS&&f.nvmlReturn==NVML_SUCCESS&&f.valueType==NVML_VALUE_TYPE_UNSIGNED_INT)instant=int(f.value.uiVal);
    size_t avail=0,total=0;
    if(stage!=-2){CU(cudaMemGetInfo(&avail,&total));}
    struct rusage r{};getrusage(RUSAGE_SELF,&r);
    fprintf(meter,"%s %d %lld %d %d %zu %zu %ld %lld\n",id,stage,t,rc?-1:int(mw),instant,avail,total,r.ru_maxrss,elapsedTool);
    fflush(meter);
}

struct Unit {int n,b,w[10];};
struct Net {int n,end[16]; Unit r[512];int out[38];};
struct Seq {int n,id[96];};
struct Codec {int ids[6]; Seq message[6][9]; Seq next;};
struct State {int mode, x[134];};
struct Packet {int bad,raw,a,code,goal,halt;float logits[6],best;Seq send;int stack[32];};
// mode 0 stock grammar, 1 protected, 2 raw, 3 raw with bypass in installed endpoint.
struct Memory {Net net;Codec dict;State state;Packet out;int ext[38];};
static Memory* dev;
static cudaEvent_t tick,tock;
static int calls;
__global__ void choose(Memory *m,const float* logits,unsigned vocab) {
    __shared__ float best[256];
    __shared__ int bi[256],err;
    int t=threadIdx.x;
    if(!t)err=0;
    __syncthreads();
    float v=-INFINITY;int id=INT_MAX;
    for(unsigned j=t;j<vocab;j+=blockDim.x){
        float y=logits[j];
        if(!isfinite(y))atomicExch(&err,1);
        if(y>v){v=y;id=j;}
    }
    best[t]=v;bi[t]=id;
    for(int len=128;len;len>>=1){
        __syncthreads();
        if(t<len && (best[t]<best[t+len] || (best[t]==best[t+len] && bi[t+len]<bi[t]))){
            best[t]=best[t+len];bi[t]=bi[t+len];
        }
    }
    if(t)return;
    Packet &o=m->out;o.bad=err;o.raw=bi[0];o.best=best[0];o.code=o.goal=o.a=-1;o.halt=0;
    if(m->state.mode==4){o.send=m->dict.next;o.send.id[0]=o.raw;return;}
    if(m->state.mode==2 || m->state.mode==3){o.send.n=1;o.send.id[0]=o.raw;return;}
    int a=0;
    for(int i=0;i<6;++i){
        int k=m->dict.ids[i];
        if(unsigned(k)>=vocab){o.bad=1;return;}
        o.logits[i]=logits[k];
        if(o.logits[i]>o.logits[a])a=i;
    }
    o.a=a;
    for(int i=0;i<6;++i)m->state.x[i]=(i==a);
    if(m->state.mode==0){
        o.send=m->dict.next;o.send.id[0]=m->dict.ids[a];o.halt=a>=4;
    }
}
// Same sparse affine + ReLU operator at every layer. No proof-specific branches.
__global__ void weighted(Memory *m){
    __shared__ int x[512];int t=threadIdx.x;
    if(t<134)x[t]=m->state.x[t];
    const Net &net=m->net;int start=134;
    for(int l=0;l<net.n;++l){
        __syncthreads();
        int i=start+t;
        if(i<net.end[l]){
            const Unit& u=net.r[i];
            int v=u.b;
            for(int k=0;k<u.n;++k){
                int w=u.w[k];v+=w>0?x[w-1]:-x[-w-1];
            }
            x[i]=max(0,v);
        }
        start=net.end[l];
    }
    __syncthreads();
    if(t)return;
    Packet &o=m->out;
    if(o.bad)return;
    for(int i=0;i<32;++i)o.stack[i]=m->state.x[6+i]=x[net.out[i]];
    int total=0,code=0,g=0;
    for(int j=0;j<6;++j){int z=x[net.out[32+j]];total+=z;code+=j*z;}
    for(int j=0;j<8;++j)g+=(j+1)*o.stack[j];
    if(total!=1 || g>8 || code>5){o.bad=1;return;}
    o.code=code;o.goal=g;o.halt=(code==5);
    o.send=m->dict.message[code][g];o.send.id[0]=m->dict.ids[o.a];
}
__global__ void deliver(Memory*m){
    Packet &o=m->out;
    if(o.bad)return;
    for(int i=0;i<32;++i)o.stack[i]=m->state.x[6+i]=m->ext[i];
    int total=0,code=0,g=0;
    for(int j=0;j<6;++j){int z=m->ext[32+j];total+=z;code+=j*z;}
    for(int j=0;j<8;++j)g+=(j+1)*o.stack[j];
    if(total!=1 || g>8 || code>5){o.bad=1;return;}
    o.code=code;o.goal=g;o.halt=(code==5);
    o.send=m->dict.message[code][g];o.send.id[0]=m->dict.ids[o.a];
}
static int mode;
static unsigned turn=0;
static std::vector<uint32_t> before,after,pairs[12];
static FILE *parity=nullptr;
static uint64_t fp(const std::vector<uint32_t>& v){
    uint64_t x=14695981039346656037ULL;
    for(auto a:v)x=(x^a)*1099511628211ULL;
    return x;
}
extern "C" void pw_head(float* logits,unsigned n,cudaStream_t stream){
    ++calls;
    before.resize(n);after.resize(n);
    CU(cudaMemcpyAsync(before.data(),logits,n*sizeof(float),cudaMemcpyDeviceToHost,stream));
    choose<<<1,256,0,stream>>>(dev,logits,n);
    CU(cudaEventRecord(tick,stream));
    if(mode==1)weighted<<<1,256,0,stream>>>(dev);
    if(mode==5){
        int a,ports[38];
        CU(cudaMemcpyAsync(&a,&dev->out.a,sizeof a,cudaMemcpyDeviceToHost,stream));
        CU(cudaStreamSynchronize(stream));auto start=ns();
        fprintf(tx,"%s %u %d\n",task,turn,a);fflush(tx);
        for(int &z:ports)ENSURE(fscanf(rx,"%d",&z)==1);
        elapsedTool+=ns()-start;
        CU(cudaMemcpyAsync(dev->ext,ports,sizeof ports,cudaMemcpyHostToDevice,stream));
        deliver<<<1,1,0,stream>>>(dev);
    }
    CU(cudaEventRecord(tock,stream));CU(cudaGetLastError());
    CU(cudaMemcpyAsync(after.data(),logits,n*sizeof(float),cudaMemcpyDeviceToHost,stream));
    CU(cudaStreamSynchronize(stream));
    if(mode==2)pairs[turn]=before;
    if(mode==0 && !turn)pairs[0]=before;
    const auto& ref=mode==3?pairs[turn]:(mode==1 && !turn)?pairs[0]:before;
    ENSURE(ref.size()==n);
    unsigned mismatches=0,altered=0;
    for(unsigned i=0;i<n;i++){mismatches+=(ref[i]!=after[i]);altered+=(before[i]!=after[i]);}
    fprintf(parity,"%d %u %u %u %u %016llx %016llx %016llx\n",mode,turn,n,mismatches,altered,(unsigned long long)fp(ref),(unsigned long long)fp(before),(unsigned long long)fp(after));
    fflush(parity);
}
using namespace std;
static void load(Net &w){
    ifstream f("weights.dat");
    f>>w.n;ENSURE(w.n==10);
    int start=134;
    for(int i=0;i<w.n;++i){
        int len=0;f>>len; ENSURE(len>0&&len<=256&&start+len<=512);
        for(int j=start;j<start+len;++j){
            Unit& u=w.r[j]; f>>u.n>>u.b; ENSURE(u.n>=0&&u.n<=10 && u.b>=-10 && u.b<=10);
            for(int k=0;k<u.n;++k){f>>u.w[k];ENSURE(u.w[k]!=0&&abs(u.w[k])<=start);}
        }
        start+=len;w.end[i]=start;
    }
    for(int &j:w.out){f>>j;ENSURE(j>=134&&j<start);}
    ENSURE(f.good());
}
static Seq encode(const pack::tok::PackTokenizer& t,string s){
    Seq v{}; v.n=1;
    for(auto k:t.encode(s)){ENSURE(v.n<96);v.id[v.n++]=k;}
    return v;
}
static vector<int> run(const char* id,GpuBackend*b,vector<int> input,int steps){
    vector<int> trail;
    int pos=0;
    for(int step=0;step<steps;step++){
        ENSURE(!input.empty() && pos+input.size()<1024);
        auto start=chrono::steady_clock::now();
        turn=step;calls=0;int status=pw_forward(b,input.data(),input.size(),pos);
        if(status)fprintf(stderr,"status=%d pos=%d n=%zu\n",status,pos,input.size());
        ENSURE(status==0&&calls==1);
        CU(cudaEventSynchronize(tock));
        float ms=0;CU(cudaEventElapsedTime(&ms,tick,tock));
        Packet o{};CU(cudaMemcpy(&o,&dev->out,sizeof o,cudaMemcpyDeviceToHost));
        auto us=chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now()-start).count();
        ENSURE(!o.bad&&o.send.n>=1&&o.send.n<=96);
        cout<<"T "<<step<<' '<<pos<<' '<<input.size()<<' '<<us<<' '<<ms*1000000<<" "<<o.raw<<" "<<o.best<<" "<<o.a<<" "<<o.code<<" "<<o.goal<<" "<<o.halt;
        for(float y:o.logits)cout<<" "<<y;
        cout<<" ";for(int z:o.stack)cout<<z;
        for(int j=0;j<o.send.n;j++)cout<<" "<<o.send.id[j];
        cout<<'\n';
        pos+=input.size();input.assign(o.send.id,o.send.id+o.send.n);
        trail.push_back(o.raw);sample(id,step);
        if(o.halt)break; // GPU transport stop. No status, action or stack interpretation on host.
    }
    return trail;
}
int main(int argc,char**argv){
    auto launch=chrono::steady_clock::now();
    ENSURE(argc==5);
    meter=fopen((string(argv[3])+".power").c_str(),"w");ENSURE(meter);
    if(string(argv[4])=="e")openOracle();else ENSURE(string(argv[4])=="i");
    ENSURE(nvmlInit_v2()==NVML_SUCCESS && nvmlDeviceGetHandleByIndex_v2(0,&gpu)==NVML_SUCCESS);
    sample("LOAD",-2);cout<<setprecision(10);
    const char* path=argv[1];bool muse=string(argv[2])=="m";
    ModelPack* pack=nullptr;ENSURE(model_pack_open(&path,1,&pack)==GPU_BACKEND_OK);
    pack::tok::PackTokenizer t;ENSURE(load_pack_tokenizer(pack,t));t.set_word_split(muse);
    model_pack_close(pack);
    Memory host{};load(host.net);
    auto &c=host.dict;
    cout<<"IDS";
    for(int i=0;i<6;++i){
        string name(1,char('A'+i));auto ids=t.encode(name);
        ENSURE(ids.size()==1&&t.decode(ids)==name);
        c.ids[i]=ids[0];cout<<" "<<ids[0];
    }
    cout<<endl;c.next=encode(t,"\nNext:"); cout<<"NEXT";for(int i=1;i<c.next.n;i++)cout<<" "<<c.next.id[i];cout<<endl;
    string title[6]={"REJECT:wrong conclusion","REJECT:QED has no proof","REJECT:no rule","REJECT:stack full","STEP_OK","PROOF_CERTIFIED"};
    Codec inlineCodec=c;
    for(int a=0;a<6;a++)for(int g=0;g<=8;++g){
        string s="\n"+title[a]+(a==5?"\n":" (goal "+to_string(g)+")\n"+(a==4?"Next:":"Retry:"));
        
        inlineCodec.message[a][g]=encode(t,s);
        if(a<4){
            string msg=title[a]+" (goal "+to_string(g)+")";
            if(muse) s="<|eot|><|start|>tool check<|message|><tool_output name=\"check\">\n"+msg+"\n</tool_output><|eot|><|start|>assistant to=user<|message|>Retry:";
            else s="<|im_end|>\n<|im_start|>tool\n"+msg+"\n<|im_end|>\n<|im_start|>assistant\n<think></think>Retry:";
        }
        c.message[a][g]=encode(t,s);
        auto& flags=c.message[a][g];
        std::vector<int> frame(flags.id+1,flags.id+flags.n);
        ENSURE(t.decode(frame)==s);
        if(a<4){
            for(auto key: (muse?std::vector<std::string>{"<|eot|>","<|start|>","<|message|>"}:std::vector<std::string>{"<|im_end|>","<|im_start|>"})){
                auto tag=t.encode(key);
                ENSURE(tag.size()==1 && std::find(frame.begin(),frame.end(),tag[0])!=frame.end());
            }
        }

        cout<<"MAP "<<a<<" "<<g;
        for(int i=1;i<c.message[a][g].n;i++)cout<<" "<<c.message[a][g].id[i];
        cout<<'\n';
    }
    for(int a=0;a<6;a++)for(int g=0;g<=8;++g){
        const auto& v=inlineCodec.message[a][g];
        cout<<"RMAP "<<a<<" "<<g;
        for(int j=1;j<v.n;j++)cout<<" "<<v.id[j];
        cout<<'\n';
    }
    GpuBackendConfig cfg{};cfg.abi_version=1;cfg.arm_mode=2;cfg.peer_gpu_ordinal=0xffffffffu;
    cfg.main_vram_bytes=72ULL<<30;cfg.kv_bits=8;cfg.kv_context_tokens=1024;
    GpuBackend* b=nullptr;GpuW2LoadSummary summary{};
    ENSURE(gpu_backend_v1_create(&cfg,&b)==GPU_BACKEND_OK);
    int rc=gpu_backend_v1_load_model(b,path,&summary);
    cerr<<"LOAD "<<rc<<" layers "<<summary.total_layers<<" bytes "<<summary.main_used_bytes<<endl;
    ENSURE(rc==0);
    CU(cudaMalloc(&dev,sizeof(Memory)));CU(cudaMemcpy(dev,&host,sizeof host,cudaMemcpyHostToDevice));
    CU(cudaEventCreate(&tick));CU(cudaEventCreate(&tock));
    parity=fopen((string(argv[3])+".bits").c_str(),"w");ENSURE(parity);ifstream in(argv[3]);ENSURE(in.good());string id,prompt,bits;int steps;
    while(in>>id>>mode>>steps>>bits && getline(in,prompt)){
        ENSURE(mode>=0&&mode<=5 && mode!=4 && (mode==5)==(child>0)&&steps>0&&steps<=16&&bits.size()==128);
        if((mode==0||mode==5||mode==2) && chrono::steady_clock::now()-launch>chrono::seconds(90)){cout<<"LIMIT"<<endl;break;}
        elapsedTool=0;sample(id.c_str(),-1);memcpy(task,id.data(),3);State state{};state.mode=mode;
        // Preregistered trial identifier only, before the first forward.
        const Codec& preset=id.back()=='R'?inlineCodec:c;
        CU(cudaMemcpy(&dev->dict,&preset,sizeof preset,cudaMemcpyHostToDevice));
        for(int i=0;i<128;++i){ENSURE(bits[i]=='0'||bits[i]=='1');state.x[6+i]=bits[i]-'0';}
        CU(cudaMemcpy(&dev->state,&state,sizeof state,cudaMemcpyHostToDevice));
        auto input=t.encode(prompt.substr(1));
        cout<<"BEGIN "<<id<<" "<<mode;
        for(int v:input){cout<<" "<<v;}cout<<endl;
        auto trail=run(id.c_str(),b,input,steps);
        if(mode==2 || mode==3){cout<<"HEX ";for(unsigned char ch:t.decode(trail))printf("%02x",ch);cout<<'\n';}
        cout<<"END "<<id<<endl;sample(id.c_str(),99);
    }
    if(child>0){fclose(tx);int status;struct rusage r{};ENSURE(wait4(child,&status,0,&r)==child&&status==0);cerr<<"LEAN_KiB "<<r.ru_maxrss<<endl;}
    cout<<"DONE"<<endl;
    gpu_backend_v1_destroy(b);CU(cudaFree(dev));return 0;
}

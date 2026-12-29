// PW7. All proof comparisons and status outputs are in pw_head's device graph.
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
static long long ns(){
    return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
struct Unit {int n,b,w[10];};
struct Net {int n,end[16]; Unit r[512];int out[38];};
struct Seq {int n,id[96];};

struct Codec {int ids[8],digit[9];Seq message[6][9],next;};
struct State {int x[134];};
struct Child {int stack[32],code;};
struct Packet {float scores[8];int rank[8],mask,a,code,goal,depth,halt;Seq send;};
struct Memory {Net net;Codec dict;float W[128];State state;Child child[8];Packet out;};
static Memory *dev;
static int K,channel,calls,injects,latent;
static cudaEvent_t tick,tock,beg,endEvent;
static bool probe;
static std::vector<unsigned> bitsOut;
__global__ void inject(Memory*m,float*x,int mode){
    int j=threadIdx.x;
    auto &o=m->out;
    float a=o.code,b=o.goal,c=o.depth;
    float y=mode==3?((j&1?1:-1)*a/4+(j&2?1:-1)*b/8+(j&4?1:-1)*c/4):
      m->W[j]+a*m->W[32+j]+b*m->W[64+j]+c*m->W[96+j];
    x[j]+=y/8;
}
extern "C" void pw_inject(float*x,unsigned n,void*s){
    if(!latent)return;
    ENSURE(n==1);++injects;
    inject<<<1,32,0,(cudaStream_t)s>>>(dev,x,latent);
}
__global__ void rankActions(Memory*m,float*logits,int n){
    auto &o=m->out;
    for(int a=0;a<n;++a){
        float y=o.scores[a]=logits[m->dict.ids[a]];
        int i=a;
        while(i && y>o.scores[o.rank[i-1]]){o.rank[i]=o.rank[i-1];--i;}
        o.rank[i]=a;
    }
}
__global__ void weighted(Memory *m){
    __shared__ int x[512];int t=threadIdx.x;
    if(t<134)x[t]=t<6?(t==min(5,m->out.rank[blockIdx.x])):m->state.x[t];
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

    Child &child=m->child[blockIdx.x];
    for(int i=0;i<32;i++)child.stack[i]=x[net.out[i]];
    int total=0,code=0;
    for(int i=0;i<6;i++){int z=x[net.out[32+i]];total+=z;code+=i*z;}
    child.code=total==1?code:-1;
}
__global__ void commit(Memory*m,int k,int ch){
    auto &o=m->out;
    int pick=-1;o.mask=0;
    for(int i=0;i<k;i++){
        int c=m->child[i].code;
        if(c<4)o.mask|=1<<o.rank[i];
        else if(pick<0)pick=i;
    }
    o.halt=pick<0 && k>1;
    int j=max(0,pick);o.a=o.rank[j];o.code=m->child[j].code;
    o.halt|=o.code==5;
    o.goal=0;o.depth=0;
    for(int i=0;i<32;i++){
        if(pick>=0)m->state.x[6+i]=m->child[pick].stack[i];
        if(m->state.x[6+i]){if(i<8)o.goal=i+1;o.depth++;}
    }
    o.send.n=1;
    if(ch==0)o.send=m->dict.message[o.code][o.goal];
    if(ch==1){o.send.n=3;o.send.id[1]=m->dict.digit[o.code];o.send.id[2]=m->dict.digit[o.goal];}
    o.send.id[0]=m->dict.ids[o.a];
}
extern "C" void pw_head(float*l,unsigned n,cudaStream_t s){
    ++calls;
    if(probe){
        bitsOut.resize(n);
        CU(cudaMemcpyAsync(bitsOut.data(),l,4*n,cudaMemcpyDeviceToHost,s));
        CU(cudaStreamSynchronize(s));return;
    }
    CU(cudaEventRecord(beg,s));
    rankActions<<<1,1,0,s>>>(dev,l,K==8?8:6);
    CU(cudaEventRecord(tick,s));
    weighted<<<K,256,0,s>>>(dev);
    CU(cudaEventRecord(tock,s));
    commit<<<1,1,0,s>>>(dev,K,channel);
    CU(cudaEventRecord(endEvent,s));CU(cudaGetLastError());
}
using namespace std;
static void load(Net &w){
    ifstream f("base/weights.dat");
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

static long long energy(){
    unsigned long long mj=0;
    if(nvmlDeviceGetTotalEnergyConsumption(gpu,&mj)!=NVML_SUCCESS)return -1;
    return mj;
}
static unsigned power(){
    unsigned p;ENSURE(nvmlDeviceGetPowerUsage(gpu,&p)==NVML_SUCCESS);return p;
}
static void forward1(GpuBackend*b,vector<int>&input,int pos,int mode){
    latent=mode;injects=calls=0;
    int rc=pw_forward(b,input.data(),input.size(),pos);
    CU(cudaDeviceSynchronize());
    if(rc||calls!=1||injects!=int(mode!=0))cerr<<"bad "<<rc<<" "<<calls<<" "<<injects<<endl;
    ENSURE(!rc&&calls==1&&injects==int(mode!=0));
}
int main(int argc,char**argv){
    ENSURE(argc==3);
    ENSURE(nvmlInit_v2()==NVML_SUCCESS && nvmlDeviceGetHandleByIndex_v2(0,&gpu)==NVML_SUCCESS);
    cout<<setprecision(10);
    const char* path=argv[1];bool muse=string(argv[2])=="m";
    ModelPack* pack=nullptr;ENSURE(model_pack_open(&path,1,&pack)==GPU_BACKEND_OK);
    pack::tok::PackTokenizer t;ENSURE(load_pack_tokenizer(pack,t));t.set_word_split(muse);
    model_pack_close(pack);
    Memory host{};load(host.net);
    auto &c=host.dict;
    cout<<"IDS";
    for(int i=0;i<8;++i){
        string name(1,char('A'+i));auto ids=t.encode(name);
        ENSURE(ids.size()==1&&t.decode(ids)==name);
        c.ids[i]=ids[0];cout<<" "<<ids[0];
    }

    cout<<endl<<"DIG";
    for(int i=0;i<9;++i){auto ds=t.encode(to_string(i));ENSURE(ds.size()==1);c.digit[i]=ds[0];cout<<" "<<ds[0];}
    cout<<endl;
    ifstream learned("projection");for(auto &w:host.W){ENSURE(learned>>w);}
    string title[6]={"REJECT:wrong conclusion","REJECT:QED has no proof","REJECT:no rule","REJECT:stack full","STEP_OK","PROOF_CERTIFIED"};
    
    for(int a=0;a<6;a++)for(int g=0;g<=8;++g){
        string s="\n"+title[a]+(a==5?"\n":" (goal "+to_string(g)+")\n"+(a==4?"Next:":"Retry:"));
        
        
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
    GpuBackendConfig cfg{};cfg.abi_version=1;cfg.arm_mode=2;cfg.peer_gpu_ordinal=0xffffffffu;
    cfg.main_vram_bytes=72ULL<<30;cfg.kv_bits=8;cfg.kv_context_tokens=1024;
    GpuBackend* b=nullptr;GpuW2LoadSummary summary{};
    ENSURE(gpu_backend_v1_create(&cfg,&b)==GPU_BACKEND_OK);
    int rc=gpu_backend_v1_load_model(b,path,&summary);
    cerr<<"LOAD "<<rc<<" layers "<<summary.total_layers<<" bytes "<<summary.main_used_bytes<<endl;
    ENSURE(rc==0);
    CU(cudaMalloc(&dev,sizeof(Memory)));CU(cudaMemcpy(dev,&host,sizeof host,cudaMemcpyHostToDevice));
    CU(cudaEventCreate(&tick));CU(cudaEventCreate(&tock));

    CU(cudaEventCreate(&beg));CU(cudaEventCreate(&endEvent));
    Packet fake{};fake.code=2;fake.goal=3;fake.depth=1;
    CU(cudaMemcpy(&dev->out,&fake,sizeof fake,cudaMemcpyHostToDevice));
    probe=true;
    for(string msg:{"A good way to preserve old maps is","For a clear explanation of gravity,"}){
        auto p=t.encode(msg);vector<int>one{c.ids[0]};
        vector<unsigned> ref;
        for(int mode:{0,0,3,4}){
            forward1(b,p,0,0);forward1(b,one,p.size(),mode);
            if(ref.empty()){ref=bitsOut;continue;}
            ENSURE(ref.size()==bitsOut.size());
            int dif=0;for(unsigned j=0;j<ref.size();++j)dif+=ref[j]!=bitsOut[j];
            cout<<"BITS "<<mode<<" "<<ref.size()<<" "<<dif<<endl;
            ENSURE(mode?dif>0:dif==0);
        }
    }
    probe=false;
    ifstream in("cases");string id,prompt,bits;int steps,unused,index=0;
    int ks[]={1,1,4,8,1,1,4,4,8},chs[]={0,1,2,2,3,4,1,3,4};
    while(in>>id>>unused>>steps>>bits && getline(in,prompt)){
        ENSURE(bits.size()==128&&steps==5);
        State state{};
        for(int i=0;i<128;++i)state.x[6+i]=bits[i]-'0';
        for(int j=0;j<9;j++){
            int arm=(j+index*5)%9;
            K=ks[arm];channel=chs[arm];
            CU(cudaMemcpy(&dev->state,&state,sizeof state,cudaMemcpyHostToDevice));
            auto input=t.encode(prompt.substr(1));int pos=0;
            cout<<"BEGIN "<<id<<" "<<arm<<" "<<K<<" "<<channel;
            for(int z:input)cout<<" "<<z;
            cout<<endl;
            long long startE=energy(),start=ns();
            for(int turn=0;turn<steps;turn++){
                auto p=power();auto a=ns();
                forward1(b,input,pos,turn&&channel>=3?channel:0);
                Packet o;State st;Child children[8];
                CU(cudaMemcpy(&o,&dev->out,sizeof o,cudaMemcpyDeviceToHost));
                CU(cudaMemcpy(&st,&dev->state,sizeof st,cudaMemcpyDeviceToHost));
                CU(cudaMemcpy(children,dev->child,sizeof children,cudaMemcpyDeviceToHost));
                auto elapsed=ns()-a;
                float ms,all;CU(cudaEventElapsedTime(&ms,tick,tock));CU(cudaEventElapsedTime(&all,beg,endEvent));
                cout<<"T "<<turn<<" "<<pos<<" "<<input.size()<<" "<<elapsed<<" "<<ms*1e6<<" "<<all*1e6<<" "<<p<<" "<<power()<<" "<<injects<<" "<<o.mask<<" "<<o.a<<" "<<o.code<<" "<<o.goal<<" "<<o.depth<<" "<<o.halt;
                for(int i=0;i<(K==8?8:6);i++)cout<<" "<<o.scores[i];
                for(int i=0;i<K;i++){
                    cout<<" "<<o.rank[i]<<" "<<children[i].code<<" ";
                    for(int z:children[i].stack)cout<<z;
                }
                cout<<" ";for(int i=6;i<38;i++)cout<<st.x[i];
                for(int i=0;i<o.send.n;i++)cout<<" "<<o.send.id[i];
                cout<<"\n";
                pos+=input.size();input.assign(o.send.id,o.send.id+o.send.n);
                if(o.halt)break;
            }
            auto wall=ns()-start,finish=energy();
            size_t avail,total;CU(cudaMemGetInfo(&avail,&total));struct rusage r{};getrusage(RUSAGE_SELF,&r);
            cout<<"END "<<wall<<" "<<startE<<" "<<finish<<" "<<r.ru_maxrss<<" "<<total-avail<<endl;
        }
        index++;
    }
    ENSURE(index==8);cout<<"DONE"<<endl;
    gpu_backend_v1_destroy(b);CU(cudaFree(dev));return 0;
}

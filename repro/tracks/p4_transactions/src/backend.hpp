#pragma once
#include <gpu_backend_v1.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <fstream>
#include <string>
#include <stdexcept>
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <iomanip>
using namespace std;
inline void must(bool ok,const char*s){if(!ok)throw runtime_error(s);}
inline long long stamp(){return chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now().time_since_epoch()).count();}
inline long long avail(){
  ifstream f("/proc/meminfo");string s;long long m;
  while(f>>s>>m){if(s=="MemAvailable:")return m*1024;getline(f,s);}
  return -1;
}
struct Model{
  GpuBackend *be=nullptr;
  GpuW2LoadSummary meta{};
  bool muse;
  long long cold=0,before=0,after=0;
  size_t fb=0,fa=0,total=0;
  int pos=0;
  Model(string key){
    must(key=="q"||key=="m","model");muse=key=="m";
    cudaDeviceProp d{};
    must(cudaGetDeviceProperties(&d,0)==cudaSuccess && d.major==12 && d.minor==1,"need sm121");
    must(cudaMemGetInfo(&fb,&total)==cudaSuccess,"meminfo");
    before=avail();
    cerr<<"GB10 "<<d.name<<" available "<<before<<" cuda free "<<fb<<endl;
    must(before>(muse?28LL:48LL)*1024*1024*1024,"headroom");
    GpuBackendConfig cfg{};cfg.abi_version=GPU_BACKEND_ABI_VERSION;
    cfg.peer_gpu_ordinal=0xffffffff;cfg.main_vram_bytes=total;
    cfg.reserve_bytes=2ull<<30;cfg.kv_context_tokens=4096;cfg.kv_bits=8;
    auto t=stamp();
    must(gpu_backend_v1_create(&cfg,&be)==GPU_BACKEND_OK && be,"create");
    auto rc=gpu_backend_v1_load_model(be,getenv(muse?"MM":"QQ"),&meta);
    cerr<<"load rc="<<rc<<" layers="<<meta.total_layers<<" main="<<meta.main_used_bytes<<" experts="<<meta.total_experts<<endl;
    must(rc==GPU_BACKEND_OK && cudaDeviceSynchronize()==cudaSuccess,"load");
    cold=stamp()-t;after=avail();must(cudaMemGetInfo(&fa,&total)==cudaSuccess,"meminfo");
    cerr<<"cold "<<cold<<" avail "<<after<<" cuda free "<<fa<<endl;
  }
  ~Model(){if(be)gpu_backend_v1_destroy(be);}
  GpuW2ForwardResult step(int tok){
    must(pos<4096 && tok>=0 && tok<(muse?202048:248320),"token");
    GpuW2ForwardRequest req{};GpuW2ForwardResult res{};
    req.num_tokens=1;req.token_ids=&tok;req.concurrency=1;req.spec_width=1;req.kv_pos=pos++;
    req.compute_logits=1;req.top_logits_k=16;
    auto rc=gpu_backend_v1_forward_step(be,&req,&res);
    must(rc==GPU_BACKEND_OK && res.num_tokens==1 && res.top_k_returned>=1 && res.top_k_returned<=16,"score");
    for(unsigned i=0;i<res.top_k_returned;i++)
      must(isfinite(res.top_token_logits[i]) && res.top_token_ids[i]>=0 && res.top_token_ids[i]<(muse?202048:248320),"finite head");
    return res;
  }
};

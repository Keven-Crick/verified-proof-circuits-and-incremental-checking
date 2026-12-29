#pragma once
#include <dlfcn.h>
#include <atomic>
#include <thread>
#include <chrono>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sys/resource.h>
#include <vector>
#include <cstdint>
#include <stdexcept>
#include <algorithm>
#include <utility>
#include <string>
#include <cstdlib>
#include <cstring>
#include <unistd.h>
inline long long ns(){return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();}
inline long rss(){struct rusage r{};getrusage(RUSAGE_SELF,&r);return r.ru_maxrss;}
inline void demand(bool ok,const char*s){if(!ok)throw std::runtime_error(s);}
struct Power{
 void *lib=dlopen("libnvidia-ml.so.1",RTLD_NOW),*dev=nullptr;
 std::atomic<bool> quit{false};std::thread monitor;
 std::vector<std::pair<long long,unsigned>> samples;
 std::string path;
 Power(std::string file):path(file){
  demand(lib,"NVML absent");
  auto init=(int(*)())dlsym(lib,"nvmlInit_v2");
  auto get=(int(*)(unsigned,void**))dlsym(lib,"nvmlDeviceGetHandleByIndex_v2");
  auto read=(int(*)(void*,unsigned*))dlsym(lib,"nvmlDeviceGetPowerUsage");
  demand(init&&get&&read&&!init()&&!get(0,&dev),"NVML init");
  unsigned w=0;demand(!read(dev,&w)&&w,"no power");samples.push_back({ns(),w});
  monitor=std::thread([this,read]{while(!quit){
    unsigned val=0;if(!read(dev,&val)&&val)samples.push_back({ns(),val});
    std::this_thread::sleep_for(std::chrono::milliseconds(10));
  }});
 }
 ~Power(){std::this_thread::sleep_for(std::chrono::milliseconds(30));quit=true;monitor.join();
  std::ofstream f(path);for(auto [stamp,value]:samples)f<<stamp<<" "<<value<<"\n";
  auto shutdown=(int(*)())dlsym(lib,"nvmlShutdown");if(shutdown)shutdown();dlclose(lib);}
};

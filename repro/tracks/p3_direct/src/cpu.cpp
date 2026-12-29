#include <cstdint>
#include <array>
#include <cassert>
#include <fstream>
#include <vector>
#include <iostream>
#include <bit>
#include <cmath>
#include <chrono>
using namespace std;
float bf(float x) {
  assert(isfinite(x));auto u=bit_cast<uint32_t>(x);
  return bit_cast<float>((u+32767+((u>>16)&1))&0xffff0000u);
}
uint8_t lut[32][4];
void load(){
 ifstream f("weights/checker.bf16",ios::binary);
 for(int op=0;op<32;op++){
  float r[8];
  for(auto& x:r){uint16_t w;assert(f.read((char*)&w,2));x=bit_cast<float>(uint32_t(w)<<16);}
  assert(r[7]==-.5f&&r[6]==128&&r[5]==1&&r[4]==16);
  auto hc=[&](int b){return bf(bf(b*(1+r[7])/sqrtf(8.f/2048+1e-6f))*.5f/4);};
  float off=expf(-r[6]);assert(off==0);float w=bf(1.f/(8+248*off));assert(w==.125f);
  for(int xy=0;xy<4;xy++){
    float sum=0;
    for(int expert=0;expert<8;expert++){
      float z=0;
      for(int k=0;k<4;k++){
        float g=bf(hc(xy/2==k/2)*r[4]), u=bf(hc(xy%2==k%2)*r[5]);
        z+=bf(bf(g/(1.f+expf(-g)))*u)*r[k];
      }
      sum=bf(sum+bf(w*bf(z)));
    }
    assert(sum==0||sum==1);lut[op][xy]=int(sum);
  }
 }
 assert(f.get()==EOF);
}
int main(int argc,char**argv){
 assert(argc==3);load();ifstream f(argv[1],ios::binary);ofstream o(argv[2],ios::binary);
 vector<int> st;int c;long long gates=0,answers=0,frames=0;
 auto tic=chrono::steady_clock::now();
 while((c=f.get())!=EOF){
  if(c==255){assert(st.size()==1);o.put(char(st[0]));answers+=st[0];frames++;st.clear();}
  else if(c==32||c==33)st.push_back(c-32);
  else{assert(c<32&&st.size()>=2);int b=st.back();st.pop_back();st.back()=lut[c][2*st.back()+b];gates++;}
 }
 assert(f.eof()&&st.empty()&&o.good()&&frames>0);
 cout<<"frames "<<frames<<" accept "<<answers<<" gates "<<gates<<" eval_seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
}

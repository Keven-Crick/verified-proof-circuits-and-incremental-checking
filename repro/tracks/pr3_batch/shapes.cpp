#include "pack_loader.h"
#include <cstdio>
#include <cstring>
int main(int argc,char**argv){
  ModelPack* p=nullptr;
  const char *path=argv[1];
  if(argc!=2||model_pack_open(&path,1,&p)!=GPU_BACKEND_OK)return 1;
  for(unsigned i=0;i<model_pack_tensor_count(p);i++){
    auto e=model_pack_get_tensor(p,i);auto s=e->view.shape;
    if(!strcmp(e->name,"meta")||!strcmp(e->name,"dense.index")||!strcmp(e->name,"experts.layout")){
      FILE*f=fopen(e->name,"wb");fwrite(e->view.host_mmap_ptr,1,e->view.nbytes<33554432?e->view.nbytes:33554432,f);fclose(f);
    }
    printf("%s %u %u %u %u\n",e->name,s[0],s[1],s[2],s[3]);
  }
  model_pack_close(p);
}

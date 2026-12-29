#ifndef PW2_SWSP_ABI_1_H
#define PW2_SWSP_ABI_1_H
#include <stdio.h>
#include <stddef.h>
#include <stdint.h>
enum { SWSP_FILE_BYTES = 43408, SWSP_RESIDENT_BYTES = 43536, SWSP_ALIGNMENT = 4,
       SWSP_MAX_BATCH = 512, SWSP_ROW_WORDS = 8192, SWSP_BAD_TAPE = 255 };
typedef struct Device Device;
#ifdef __cplusplus
extern "C" {
#endif
int host_load(Device*,const void*,size_t);
long long host_run(const Device*,const uint8_t*,const int*,int,int,uint8_t*,int,int);
int host_row(const Device*,int,int,int,uint16_t*);
#ifdef __cplusplus
}
#endif
#ifndef SWSP_HOST_ONLY
#include <cuda_runtime_api.h>
#ifdef __cplusplus
extern "C" {
#endif
int sw_load(const void*,int,const unsigned*,Device*,int*,int,cudaStream_t);
int sw_run(const Device*,const uint8_t*,const int*,int,int,uint8_t*,int,cudaStream_t);
int sw_rows(const Device*,uint16_t*,int*,int,cudaStream_t);
int sw_backend_probe(const char*,const Device*,uint16_t*,int*,int,cudaStream_t);
int sw_stack(const Device*,const uint8_t*,const int*,int,int,uint8_t*,cudaStream_t);
#ifdef __cplusplus
}
#endif
#endif
#endif

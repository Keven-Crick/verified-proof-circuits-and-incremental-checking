from pathlib import Path as P
import ctypes as C,os,struct,time,json,subprocess,hashlib
from pack import need,sha
GROUPS=('identity','illtyped','composition','higher','rup')
def split(name):
    return P('out/'+name+'.wire').read_bytes()[:-1].split(b'\xff')
def choose(k,B,lo=0,hi=None):
    w=split(k)
    if len(w)==1:w*=B
    h=json.loads(P('out/'+k+'.json').read_text())
    h=[x[1] for x in h]*(B if len(h)==1 else 1)
    return [(i,w[i:i+B],sum(h[i:i+B])) for i in range(lo,len(w) if hi is None else hi,B)]
def inputs(rows):
    raw=b''.join(w+b'\xff' for w in rows);ids=[0]
    for w in rows:ids.append(ids[-1]+1+len(w))
    return raw,struct.pack('<%di'%len(ids),*ids)
def reps(n):return max(1,min(5000,40000//n))
def order(j):return ['cpu','cuda','rv','lut','fold','dense'][j:]+['cpu','cuda','rv','lut','fold','dense'][:j]
class CPUs:
    def __init__(self):
        self.proc=subprocess.Popen(['qemu-riscv32','out/rv'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.lib=C.CDLL('./out/host.so')
        V=C.c_void_p;I=C.c_int
        self.run=self.lib.host_run;self.run.argtypes=[V,V,V,I,I,V,I,I];self.run.restype=C.c_longlong
        self.lib.host_load.argtypes=[V,V,C.c_size_t]
        self.d=C.create_string_buffer(43536)
        data=P('data/checker.swsp').read_bytes()
        need(self.lib.host_load(self.d,data,len(data))==0,'load')
    def test(self,name,raw,idx,B,truth):
        n=reps(len(raw))
        if name=='rv':
            self.proc.stdin.write(struct.pack('<3i',B,len(raw),n)+raw);self.proc.stdin.flush()
            dt=struct.unpack('<Q',self.proc.stdout.read(8))[0]
            ans=self.proc.stdout.read(B)
        else:
            b=C.create_string_buffer(B)
            dt=self.run(self.d,raw,idx,len(raw),B,b,int(name=='lut'),n)
            ans=b.raw
        need(dt>0 and ans==truth,'host result')
        return [n,dt]
    def close(self):
        self.proc.stdin.write(bytes(12));self.proc.stdin.close()
        need(self.proc.wait()==0,'rv close')
def run(out):
    c=CPUs()
    for name in GROUPS:
        for B in [1,8,32,128,512]:
            for i,rows,h in choose(name,B):
                b,x=inputs(rows);t=bytes([int(name!='illtyped')])*B
                for j in range(3):
                    rec={m:c.test(m,b,x,B,t) for m in order(2*j) if m in ('cpu','lut','rv')}
                    print(json.dumps([name,B,i,h,j,sha(b),rec],separators=(',',':')),file=out)
    c.close()
if __name__=='__main__':
    with P('results/cpu.jsonl').open('w') as f:run(f)

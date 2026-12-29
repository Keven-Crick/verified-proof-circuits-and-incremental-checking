import os,time,json
from dense import Native,fn,ptr,t,C,V,I
from matched import need,sha,CPUs,inputs,P,choose
from nv import Sensor
def main():
    os.sched_setaffinity(0,{19})
    lib=Native()
    fn2=fn(C.CDLL('./out/bitstack.so'),'sw_stack',V,V,V,I,I,V,V)
    def make(rows,B):
        raw,ix=inputs(rows)
        w=t.frombuffer(bytearray(raw),dtype=t.uint8).cuda()
        idx=t.frombuffer(bytearray(ix),dtype=t.int32).cuda()
        dst=t.empty(len(rows),dtype=t.uint8,device='cuda')
        arg=[(ptr(lib.d),ptr(w),ptr(idx)+4*i,len(raw),min(B,len(rows)-i),ptr(dst)+i) for i in range(0,len(rows),B)]
        def run(new):
            # Keep allocations alive through the final launch.
            _=(w,idx,dst)
            if new:
                for a in arg:need(fn2(*a,lib.stream)==0,'new launch')
            else:
                for a in arg:need(lib.run(*a,1,lib.stream)==0,'old launch')
        return run,lambda:dst.cpu().numpy().tobytes(),sha(raw)
    allw=P('out/all.wire').read_bytes()[:-1].split(b'\xff')
    r,out,h=make(allw,512);r(True)
    ans=out();need(ans==P('data/receipts/answers').read_bytes(),'stack corpus')
    P('results/stack.u8').write_bytes(ans)
    invalid=[bytes([32,i]) for i in range(32)]+[bytes([33,33,i]) for i in range(34,255)]+[b'',b' '+b' '*64,bytes([32])*64+bytes([0])*63,bytes([33])*64+bytes([0])*63,bytes([32])*65+bytes([0])*64,b'  ',b' '*8193]
    r,out,_=make(invalid,512);r(True);need(out()==bytes([255])*255+bytes([0,1])+bytes([255])*3,'malformed')
    del allw
    cpu=CPUs();sensor=Sensor();runs=[]
    for name in ['higher','rup']:
        for B in (1,8,32,128,512):
            chunks=choose(name,B)
            inp=[inputs(c[1]) for c in chunks]
            rows=[f for c in chunks for f in c[1]]
            run,get,digest=make(rows,B)
            ref=bytes([1])*len(rows)
            for new in [False,True]:run(new);need(get()==ref,'warmup')
            stats=[]
            for j in range(3):
                sample={}
                names=['fold','stack','lut']
                for m in names[j:]+names[:j]:
                    if m=='lut':
                        vals=[cpu.test(m,w,x,B,ref[:B]) for w,x in inp]
                        sample[m]=sum(dt/n for n,dt in vals)
                        continue
                    t.cuda.synchronize();a=time.monotonic_ns();n=0
                    while True:
                        run(m=='stack');t.cuda.synchronize();n+=1
                        z=time.monotonic_ns()
                        if z-a>=90000000:break
                    need(get()==ref,'verdict')
                    sample[m]=[n,a,z]
                stats.append(sample)
            print(name,B,flush=True)
            runs.append(dict(id=name+'.'+str(B)+'.0',digest=digest,n=len(rows),
                        gates=sum(len(f)//2 for f in rows),hints=sum(c[2] for c in chunks),trials=stats))
    cpu.close()
    P('results/stack.json').write_text(json.dumps(dict(points=sensor.stop(),runs=runs,malformed=258,boundary=2))+'\n')
if __name__=='__main__':main()

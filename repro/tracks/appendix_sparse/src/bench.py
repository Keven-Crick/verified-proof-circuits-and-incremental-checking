"""Resumable paired trials. No dense construction in the main sparse sweep."""
import time
started=time.monotonic()
import sys,json,os,struct,resource
from pathlib import Path as P
from matched import CPUs,inputs,choose,order,GROUPS,need,sha
from dense import Native,setup,t,ptr,layout
from nv import Sensor
class Null:
    def sample(self):pass
def jobs(mode):
    if mode=='fast':
        for k in GROUPS:
            for b in [1,8,32,128,512]:yield k,b,0
    else:
        for b in [1,8,32,128]:
            for k in GROUPS:yield k,b,0
        # Finish LRAT across a whole width before moving to narrower batches.
        for b in [128,32,8,1]:
            for i in range(b,2048,b):yield 'rup',b,i
        for b in [128,32,8,1]:
            for i in range(b,512,b):yield 'higher',b,i
def key(k,b,i):return k+'.'+str(b)+'.'+str(i)
def done(mode):
    return {r['id'] for path in P('results').glob(mode+'-*.json') for r in json.loads(path.read_text())['runs']}
def measure(fn,minimum):
    t.cuda.synchronize()
    a=time.monotonic_ns();n=0
    while True:
        fn();t.cuda.synchronize();n+=1
        z=time.monotonic_ns()
        if z-a>=minimum:return [n,a,z]
def batch(lib,net,cpu,k,B,i):
    sweep=net is None
    chunks=choose(k,B,i,None if sweep else i+B)
    raw,idx=inputs([x for _,rows,_ in chunks for x in rows]);n=len(chunks)*B
    ref=bytes([int(k!='illtyped')])*n
    w=t.frombuffer(bytearray(raw),dtype=t.uint8).cuda()
    loc=t.frombuffer(bytearray(idx),dtype=t.int32).cuda()
    out=t.empty(n,dtype=t.uint8,device='cuda')
    args=[(ptr(lib.d),ptr(w),ptr(loc)+4*r,len(raw),B,ptr(out)+r) for r in range(0,n,B)]
    hp=[inputs(rows) for _,rows,_ in chunks]
    def call(f):
        for a in args:need(lib.run(*a,f,lib.stream)==0,'launch')
    def read():need(out.cpu().numpy().tobytes()==ref,'sparse')
    def eager():
        net.status.clear();net.router.clear()
        ans,internal,blocks=net(plan,Null())
        need(bytes(ans)==ref and sum(blocks)==len(raw)//2-n,'dense')
        if prior:need(prior[0]==internal,'repeat')
        else:prior.append(internal)
    if not sweep:
        prior=[];plan=layout(chunks[0][1])
    for f in [0,1]:call(f);read()
    runs=[]
    for r in range(3):
        stats={}
        for name in order(2*r):
            if name=='dense':
                if not sweep:stats[name]=measure(eager,0)
            elif name in ('cuda','fold'):
                stats[name]=measure(lambda:call(int(name=='fold')),80000000 if sweep else 0)
                read()
            else:
                vals=[cpu.test(name,w0,x0,B,ref[:B]) for w0,x0 in hp]
                stats[name]=sum(dt/reps for reps,dt in vals)
        runs.append(stats)
    return dict(id=key(k,B,i),n=n,gates=len(raw)//2-n,hints=sum(q[2] for q in chunks),digest=sha(raw),trials=runs,
                internal=None if sweep else prior[0])
@t.inference_mode()
def main(mode):
    need(mode in ('fast','paired'),'mode')
    os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
    # Torch and the independent host baselines share one scheduling core.
    t.set_num_threads(1)
    ks=done(mode);todo=[x for x in jobs(mode) if key(*x) not in ks]
    if not todo:return
    if mode=='paired':net,lib=setup()
    else:net,lib=None,Native()
    cpu=CPUs()
    if net is not None:
        g=t.arange(128,device='cuda')
        net.call((g//2)%2,g%2,g//4);t.cuda.synchronize()
    sensor=Sensor();runs=[]
    for k,b,i in todo:
        if runs and time.monotonic()-started>82:break
        runs.append(batch(lib,net,cpu,k,b,i))
        print(mode,key(k,b,i),round(time.monotonic()-started,3),flush=True)
    cpu.close();samples=sensor.stop()
    P('results/'+mode+'-'+str(len(ks)).zfill(5)+'.json').write_text(json.dumps(dict(
        runs=runs,points=samples,peak=t.cuda.max_memory_allocated(),rssKiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        core=list(os.sched_getaffinity(0)),wall=time.monotonic()-started),separators=(',',':'))+'\\n')
if __name__=='__main__':main(sys.argv[1])

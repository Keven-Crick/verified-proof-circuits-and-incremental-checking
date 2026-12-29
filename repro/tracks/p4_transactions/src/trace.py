"""Read raw runtime transcripts, reconstruct tokens, and check from the root."""
from pathlib import Path as P
from math import isfinite
from statistics import median
from struct import pack
from bisect import bisect_left
from bank import need,sha
LENS={10:5,50:10,200:20,1000:50}
def meter(tag):
    d=[tuple(map(int,s.split())) for s in P('results/'+tag+'.power').read_text().splitlines()]
    need(len(d)>2 and all(t>0 and w>0 for t,w in d) and all(a[0]<b[0] for a,b in zip(d,d[1:])),'power')
    def energy(a,b):
        need(d[0][0]<=a<b<=d[-1][0],'window')
        def interp(t):
            j=max(1,bisect_left(d,(t,)))
            x,y=d[j-1];u,v=d[j]
            return t,y+(v-y)*((t-x)/(u-x))
        z=[interp(a)]+[(s,w) for s,w in d if a<s<b]+[interp(b)]
        return sum((u-x)*(y+v) for (x,y),(u,v) in zip(z,z[1:]))/2e12
    return energy
class Log:
    def __init__(self,raw):self.lines=iter(raw.splitlines())
    def pop(self,tag):
        z=next(self.lines,'').split();need(z and z[0]==tag,'sequence '+tag)
        return z[1:]
    def nums(self,tag):return list(map(int,self.pop(tag)))
    def bank(self):
        a,b,w,s=self.nums('B');need(0<a<b and [w,s]==[470016,76800],'bank')
        costs=[]
        for size in [1,10,50]:
            k,n,dt=self.nums('U')
            need(k==size and n==6*k and dt>0,'uninstall')
            costs.append(dt)
        return a,b,costs
    def end(self):need(next(self.lines,None)==None,'trailing')
def trial(r,m,L,B,after,power):
    g=1+51*L//2;N=L//2;count=33+L//32 if m=='m' else 1
    l,b,gg,mem,tmp,t0=r.nums('P')
    need([l,b,gg,mem,tmp]==[L,B,g,32*count+16,32] and t0>after,'geometry')
    clk=t0;cache=[[0]*8 for _ in range(count)]
    ts=[];steps=[];path=[];terms=[];records=[];visits=0;positions=1
    def point(n,x):
        rem=g-x;k=L-n
        j=(32+n//32 if n%32==0 else n%32) if m=='m' else 0
        cache[j]=[n,x,1,rem,g,L,max(1,rem-50*(k-1)),min(50,rem-k+1)]
    point(0,1)
    def feed(w):
        nonlocal clk
        a,b,c,d,f,u,v=r.pop('T');u,v=int(u),int(v)
        need(int(a)==w,'feedback token')
        z=list(map(int,[b,c,d]))
        need(all(0<=i<(202048 if m=='m' else 248320) for i in z) and isfinite(float(f)),'logits')
        need(clk<=u<v,'T order');clk=v;ts.append(v-u)
        return z
    def infer(tok,delta):
        nonlocal visits,clk,positions
        n=len(path);x=1
        for port,claim in path:
            x+=port;need(1<=port<=50 and x==claim,'prefix')
        visits+=n+1;positions+=len(ts)
        lo=max(1,g-x-50*(L-n-1));hi=min(50,g-x-(L-n-1))
        need(lo<=hi,'grammar')
        port=lo+tok%(hi-lo+1);expected=x+port;claim=expected+delta
        if delta==0:
            path.append((port,claim));x=claim;point(n+1,x)
        row=[8 if delta else 0,expected,claim,g-x,len(path),x]
        a=r.nums('A')
        need(a[:4]==[tok,delta,port,claim],'proposal')
        need(a[4:-2]==row,'receipt')
        need(clk<=a[-2]<a[-1],'A order')
        clk=a[-1];steps.append(clk-a[-2]);terms.append((port,claim));records.append(row)
        return port,row
    for i in range(5):z=feed((29 if m=='m' else 16)+i)
    for j in range(N):
        p,_=infer(z[0],0)
        bad=(j+1)*B//N>j*B//N
        q,rec=infer(z[1],1+z[2]%7 if bad else 0)
        if bad:
            for value in rec[:4]:z=feed(100+value)
            q,_=infer(z[0],0)
        z=feed(1000+50*(p-1)+q-1)
    nt,x,rss,t1=r.nums('E')
    need(x==g==path[-1][1] and len(steps)==L+B and nt==len(ts)==5+N+4*B and rss>0 and t1>=clk,'goal')
    for j,cell in enumerate(cache):need(r.nums('C')==[j,*cell],'cache')
    data=pack('<4i',L,L+B,g,visits)+b''.join(pack('<2i',*q) for q in terms)+b''.join(pack('<6i',*q) for q in records)
    flop=6*6656*19968*52 if m=='m' else 6*2048*512*8*40
    return t1,data,dict(model=m,L=L,B=B,goal=g,calls=nt,attempts=L+B,visits=visits,fromRootPositions=positions,
      ns=t1-t0,energy=power(t0,t1),peakKiB=rss,lane=mem,receipt=tmp,medianT=median(ts),medianA=median(steps),
      networkNs=sum(ts),proofNs=sum(steps),ffnEstimate=flop*nt,ffnRootEstimate=flop*positions,
      distinctPorts=len(set(t[0] for t in path)),shaTape=sha(data))
def parse(tag,raw=None):
    if raw is None:raw=P('results/'+tag+'.txt').read_text()
    power=meter(tag);r=Log(raw);a,b,undo=r.bank();m=tag[0]
    z=r.pop('M');need(z[0]==m,'model')
    layers,experts,alloc,cold,av0,av1,fb,fa,s,t,rss=map(int,z[1:])
    need(layers==(52 if m=='m' else 40) and min(alloc,cold,av0,av1,fb,fa,rss)>0 and s+cold<=t<=a,'load')
    meta=dict(start=s,end=t,admitNs=b-a,undoNs=undo,main=alloc,layers=layers,experts=experts,loadNs=cold,
              avBefore=av0,avAfter=av1,cudaBefore=fb,cudaAfter=fa,initJ=power(s,t))
    ans={};clock=b
    for L,B in LENS.items():
        if (L==1000)==tag.endswith('long'):
            clock,data,d=trial(r,m,L,B,clock,power);ans[m+str(L)]=(data,d)
    r.end();meta['jobJ']=power(s,clock);meta['jobNs']=clock-s
    return ans,meta
def collect(tags=('m-short','m-long','q-short','q-long')):
    cases={};meta={}
    for tag in tags:
        p,meta[tag]=parse(tag);cases.update(p)
    return cases,meta

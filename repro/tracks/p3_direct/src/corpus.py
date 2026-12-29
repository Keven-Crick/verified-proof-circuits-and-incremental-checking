import sys,random,hashlib
from pathlib import Path
from dataclasses import dataclass
@dataclass
class Case:
    name:str
    tokens:list
    valid:int
    hints:int=0
def arr(a,b):return [16]+a+b
def lam(p):return [256]+p
def app(a,p,q):return [257]+a+p+q
def arrow(seq):
    t=seq[-1]
    for a in reversed(seq[:-1]):t=arr(a,t)
    return t
def D(name,t,p,v=1):return Case(name,[248040,0]+t+p,v)
def regressions():
    p,q,r=[0],[1],[2]
    yield D('identity',arr(p,p),lam([0]))
    yield D('illtyped',arr(p,q),lam([0]),0)
    yield D('composition',arrow([arr(p,q),arr(q,r),p,r]),[256]*3+app(q,[1],app(p,[2],[0])))
    for t,p in [([291],[258]),([290],[259,1]),([291],[260]),([17],[261]),([17],[262,261]),([18],[279]),([274],[4407,279]),([18],[4391])]:
        yield D('primitive',t,p)
def examples(seed,small=False):
    yield from regressions()
    rng=random.Random(int.from_bytes(seed,'little'))
    seen=set()
    for kind,num in [('chain',4096),('fork',2048)]:
        for i in range(12 if small else num):
            n=(3 if kind=='chain' else 4)+i%10
            while True:
                atom=rng.sample(range(16),n)
                if tuple(atom) not in seen:break
            seen.add(tuple(atom))
            a=[[j] for j in atom]
            if kind=='chain':
                args=[arr(x,y) for x,y in zip(a,a[1:])]+[a[0]]
                def proof(v):
                    b=[v]
                    for j in range(n-1):b=app(a[j],[n-1-j],b)
                    return [256]*n+b
            else:
                args=[arr(a[0],arr(a[1],a[2]))]+[arr(a[j],a[j+1]) for j in range(2,n-1)]+a[:2]
                def proof(v):
                    b=app(a[1],app(a[0],[n-1],[1]),[v])
                    for j in range(2,n-1):b=app(a[j],[n-j],b)
                    return [256]*n+b
            typ=arrow(args+[a[-1]])
            yield D(kind,typ,proof(0))
            for j in range(5):yield D(kind+'-bad-var',typ,proof(j+1 if j+1<n else 200+j),0)
            for j in range(5):yield D(kind+'-bad-result',typ[:-1]+[(atom[-1]+j+1)%16],proof(0),0)
    # Held-out higher-order family. Never constructed by the development command.
    for i in range(0 if small else 512):
        n=13+i%4
        a=[[x] for x in rng.sample(range(16),n)]
        dom=arr(a[0],a[1])
        args=[arr(dom,a[2])]+[arr(a[j],a[j+1]) for j in range(2,n-1)]+[a[1]]
        typ=arrow(args+[a[-1]])
        def nested(v):
            b=app(dom,[n-2],lam([v]))
            for j in range(2,n-1):b=app(a[j],[n-1-j],b)
            return [256]*(n-1)+b
        yield D('higher',typ,nested(1))
        for j in range(5):yield D('higher-bad',typ,nested(j+2),0)
        for j in range(5):yield D('higher-index',typ[:-1]+[(a[-1][0]+j+1)%16],nested(1),0)
    order=list(range(2048));rng.shuffle(order)
    for i in order[:12 if small else 2048]:
        x=i%16
        def proof(base):
            a=[263+x,279+base]
            for j in range(7):
                a=[295+273*x,(4391 if i>>(4+j)&1 else 279)+x]+a
            return [4407+x]+a
        yield D('transport',[274+x],proof(0))
        for j in range(1,6):yield D('transport-bad-base',[274+x],proof(j),0)
        for j in range(1,6):yield D('transport-bad-index',[274+(x+j)%16],proof(0),0)
    seen=set()
    for i in range(12 if small else 2048):
        n=4+i%9
        while True:
            lits=[j*2+rng.randrange(2) for j in rng.sample(range(16),n)]
            if tuple(lits) not in seen:break
        seen.add(tuple(lits))
        cs=[[lits[0]]]+[[a^1,b] for a,b in zip(lits,lits[1:])]+[[lits[-1]^1]]
        f=[248040,1,len(cs)]+sum(([len(c)]+c for c in cs),[])
        st=[1,31,1,lits[1],lits[0],131073,2,0,0,31*32+lits[1]]+[j*32+lits[j] for j in range(2,n)]+[131072+n]
        yield Case('rup',f+st,1,n+2)
        for k,(idx,v) in enumerate([(3,lits[1]^1),(4,lits[0]^1),(5,131072+n),(7,31),(7,2),(9,lits[1]),(9,31*32+(lits[1]^1)),(10,64+(lits[2]^1)),(-1,131072)]):
            s=st.copy();s[idx]=v
            yield Case('rup-invalid',f+s,0,n+2)
        yield Case('satisfiable',f[:-1]+[lits[-1]]+st,0,n+2)
def panel_ids(items):
    # first and last depth for each held-out family, positives and all ten mutations
    ids=list(range(11))
    for k in ('chain','fork','transport','rup'):
        xs=[i for i,c in enumerate(items) if c.name==k]
        for j in (0,8 if k=='rup' else 9):
            ids.extend(range(xs[j],xs[j]+11))
    extra=[i for i,c in enumerate(items) if c.name=="higher"]
    if extra:
        for j in (0,3):ids.extend(range(extra[j],extra[j]+11))
    return ids
def save(items):
    ids=panel_ids(items)
    lines=[' '.join(map(str,x.tokens))+'\n' for x in items]
    Path('cases').write_text(''.join(lines))
    Path('panel').write_text(''.join(lines[i] for i in ids))
    Path('labels').write_bytes(bytes(x.valid for x in items))
if __name__=='__main__':save(list(examples(bytes.fromhex(Path('receipts/seed').read_text()),'dev' in sys.argv)))

"""Deterministic constructors. Expected first faults are assigned before either engine runs."""
from terms import *
from pathlib import Path
from itertools import combinations,product
from random import Random
from hashlib import sha256
from collections import Counter
import sys

def rows(b):
    assert len(b)%8==0
    return b''.join(bytes([len(chunk)//8,0,0,0])+chunk.ljust(120,b'\0')
                    for i in range(0,len(b),120) for chunk in [b[i:i+120]])

def word(op,a=0,b=0,s=0):
    return struct.pack('<BBHHH',op,s,a,b,0)

def sat(cs,ss):
    buf=[bytes([15,87,1,0])+struct.pack('<HH',len(cs),len(ss))]
    def add(op,c,hs):
        buf.append(word(op,len(c),len(hs)))
        buf.extend(word(18,abs(x)-1,s=int(x>0)) for x in c)
        buf.extend(word(19,i) for i in hs)
    for c in cs:add(16,c,[])
    for step in ss:
        if type(step)==int:buf.append(word(20,step))
        else:add(17,*step)
    return b''.join(buf)

def php(k):
    x=lambda i,j:1+i*k+j
    return [[x(i,j) for j in range(k)] for i in range(k+1)]+[
        [-x(i,j),-x(h,j)] for j in range(k) for i,h in combinations(range(k+1),2)]

def graph(w):
    # Odd wheel with w rim vertices, including K4 when w=3.
    edges=[(0,i+1) for i in range(w)]+[(i+1,(i+1)%w+1) for i in range(w)]
    return [[3*i+j for j in (1,2,3)] for i in range(w+1)]+[
        [-3*i-j,-3*h-j] for i,h in edges for j in (1,2,3)]

def tseitin(rng,n):
    edges=[(i,(i+1)%n) for i in range(n)]+[(i,i+n//2) for i in range(n//2)]
    charge=[rng.randrange(2) for i in range(n-1)]
    charge.append(1-sum(charge)%2)
    out=[]
    for i,q in enumerate(charge):
        adj=[j+1 for j,e in enumerate(edges) if i in e]
        for bits in product((0,1),repeat=len(adj)):
            if sum(bits)%2!=q:out.append([-x if b else x for x,b in zip(adj,bits)])
    return out

def refute(cs,rng):
    # A conflict under assumptions learns their negated disjunction.
    db=cs.copy()
    steps=[]
    def visit(path):
        trail=set(path)
        hints=[]
        while True:
            best=None
            for i,c in enumerate(db):
                if c is None or any(x in trail for x in c):continue
                left=[x for x in c if -x not in trail]
                if len(left)<=1:
                    hints.append(i)
                    if not left:
                        cl=[-x for x in path]
                        db.append(cl)
                        steps.append((cl,hints))
                        return len(db)-1
                    trail.add(left[0])
                    break
                if best is None or len(left)<len(best):best=left
            else:
                assert best
                l=rng.choice(best)
                a=visit(path+[l])
                b=visit(path+[-l])
                cl=[-x for x in path]
                steps.append((cl,[a,b]))
                db.append(cl)
                steps.extend([a,b])
                # Later recursion must ignore the two tombstones.
                db[a]=db[b]=None
                return len(db)-1
    visit([])
    while type(steps[-1])==int:steps.pop()
    return steps

def instance(kind,i,rng):
    cs=(php(2+i%2) if kind=='php' else graph(3+2*(i%2)) if kind=='wheel'
        else tseitin(rng,4+2*(i%2)))
    perm=list(range(1,1+max(abs(x) for c in cs for x in c)))
    rng.shuffle(perm)
    cs=[[(1 if x>0 else -1)*perm[abs(x)-1] for x in c] for c in cs]
    rng.shuffle(cs)
    for c in cs:rng.shuffle(c)
    return cs,refute(cs,rng)

def decl(args,t,v):return encode(lower(bind('p',args,t)),lower(bind('l',args,v)))

def qlean():
    a,b,c,f,g,x='abcfgx'
    args=[(a,U(0)),(x,a)]
    yield 'identity',0,0,decl(args,a,x)
    bad=decl(args,a,A(x,x))
    yield 'ill_application',4,bad[4],bad
    args=[(t,U(0)) for t in (a,b,c)]+[(f,P(a,b)),(g,P(b,c)),(x,a)]
    yield 'composition',0,0,decl(args,c,A(g,A(f,x)))

def chain(bits,x):
    for k in bits:x=S(x) if k=='2' else A('fg'[int(k)],x)
    return x

def positives(bits,held=True):
    p,n,k,h,f,g,x,y,z='pnkhfgxyz'
    at=lambda i:A(p,i)
    end=pi(k,N,P(at(k),at(k)))
    step=pi(k,N,P(at(k),at(S(k))))
    args=[(p,P(N,U(0))),(z,at(Z)),('s',step),(f,end),(g,end),(n,N)]
    ih=h
    cut=6 if held else len(bits)
    for ch in bits[:cut]:ih=A('fg'[int(ch)],k,ih)
    ih=A('s',k,ih)
    for ch in bits[cut:]:ih=A('fg'[int(ch)],S(k),ih)
    yield 'induct',decl(args,at(n),D(p,z,lam(k,N,lam(h,at(k),ih)),n))
    args=[(f,P(N,N)),(g,P(N,N)),(x,N),(y,N),(h,E(x,y))]
    def lift(bs,x,y,h):
        u=chain(bs,x)
        return T(lam(k,N,E(u,chain(bs,k))),x,y,h,R(u))
    a,b=bits[:6],('2' if held else '')+bits[6:]
    u,v=chain(a,x),chain(a,y)
    goal=E(chain(b,u),chain(b,v))
    yield 'congruence',decl(args,goal,lift(b,u,v,lift(a,x,y,h)))
    def lemma(bs):return decl(args,E(chain(bs,x),chain(bs,y)),lift(bs,x,y,h))
    first=A(C(0),f,g,x,y,h)
    yield 'lemmas',lemma(a)+lemma(b)+decl(args,goal,A(C(1),f,g,u,v,first))

def negatives(bits):
    f,g='fg'
    F=P(N,N)
    args=[(f,F),(g,F)]
    v=chain(bits,Z)
    good=decl(args,N,v)
    for key,code,body in [
        ('index',1,A(V(2),v)),('constant',2,A(C(0),v)),('sort',3,L(v,Z)),
        ('apply',4,A(v,Z)),('domain',6,A(L(N,v),N)),('succ',7,S(R(v))),
        ('recursor',9,D(L(N,N),R(v),L(N,L(N,V(0))),Z)),
        ('equality',12,E(N,v)),('transport',15,T(L(N,N),v,S(v),R(v),Z)),
        ('target',17,R(v))]:
        b=decl(args,N,body)
        yield key,code,b[4],b
    yield 'cycle',26,good[4],good[:-6]+bytes([good[4]])+good[-5:]
    yield 'truncated',20,0,good[:-8]
    yield 'fuel',-1,0,good[:3]+b'\x03'+good[4:]
    yield 'link',27,good[4],good[:-6]+good[-5:-4]+good[-5:]

def verdict(code,j):
    return f"{'A' if not code else 'I' if code<0 else 'R'} {abs(code)} {j}"

def cases(seed,dev=False):
    rng=Random(seed)
    for tag,e,j,b in qlean():yield tag,e,j,rows(b)
    for a in rng.sample(range(4096),6 if dev else 3360):
        for tag,b in positives(format(a,'012b'),not dev):yield tag,0,0,rows(b)
    for kind in ('php','wheel','tseitin'):
        for i in range(4 if dev else 128):
            cs,ss=instance(kind,i,rng)
            b=sat(cs,ss)
            yield kind,0,0,rows(b)
            c,hs=ss[0]
            for tag,e,j,bad in [
                ('bad_hint',30,0,[(c,[65535])]+ss[1:]),
                ('no_conflict',30,0,[(c,hs[:-1])]+ss[1:]),
                ('missing_empty',32,len(ss)-1,ss[:-1]),
                ('dead',30,1,[hs[0]]+ss),
                ('twice_deleted',31,1,[0,0]+ss),
                ('after_empty',33,len(ss)-1,ss+[0]),
                ('width',-6,0,[([1]*33,hs)]+ss)]:
                yield tag,e,j,rows(sat(cs,bad))
            yield 'sat_truncated',43,0,rows(b[:-8])
            yield 'row_truncated',40,0,rows(b)[:-1]
    for a in rng.sample(range(8192),12 if dev else 7200):
        for tag,e,j,b in negatives(format(a,'013b' if dev else '014b')):yield tag,e,j,rows(b)

def generate(dest,seed,dev=False):
    counts=Counter()
    seen=set()
    dest=Path(dest)
    with (dest/'frames').open('wb') as packets,(dest/'expected').open('w') as results,(dest/'index').open('w') as index:
        for key,e,j,a in cases(seed,dev):
            dg=sha256(a).hexdigest()
            assert dg not in seen,(key,dg)
            seen.add(dg)
            packets.write(frame(a))
            print(verdict(e,j),file=results)
            print(key,dg,len(a),file=index)
            counts[key]+=1
    print(json.dumps(counts,sort_keys=True,indent=2))
if __name__=='__main__':generate(sys.argv[1],sys.argv[2],len(sys.argv)>3)

"""PW term assembler. Named binders are a convenience for offline authors only."""
from functools import reduce
import json,struct
def U(i):return (0,i)
def V(i):return (1,i)
def P(a,b):return (2,a,b)
def L(a,b):return (3,a,b)
def A(f,*xs):return reduce(lambda e,x:(4,e,x),xs,f)
N=(5,);Z=(6,)
def S(x):return (7,x)
def D(p,z,f,x):return (8,p,z,f,x)
def E(x,y,a=N):return (9,a,x,y)
def R(x,a=N):return (10,a,x)
def T(p,x,y,h,w):return (11,p,x,y,h,w)
def C(i):return (12,i)
def bind(b,args,t):
    for v,a in reversed(args):t=(b,v,a,t)
    return t
def lam(v,a,t):return ('l',v,a,t)
def pi(v,a,t):return ('p',v,a,t)
def lower(x,c=()):
    if type(x)==str:return V(c.index(x))
    if x[0] in ('l','p'):
        return (3 if x[0]=='l' else 2,lower(x[2],c),lower(x[3],(x[1],)+c))
    if x[0] in (0,1,12):return x
    if x[0] in (2,3):return (x[0],lower(x[1],c),lower(x[2],(None,)+c))
    return (x[0],*(lower(y,c) for y in x[1:]))
def encode(t,v,fuel=96):
    rows=[]
    def word(k,i,xs):
        rows.append(bytes([k,i,*xs]+[0]*(6-len(xs))))
        return len(rows)
    def f(x):
        if x[0] in (0,1,12):return word(*x,[])
        return word(x[0],0,list(map(f,x[1:])))
    n=word(13,0,[f(t),f(v)])
    if n>255:raise ValueError(('oversized page',n))
    return bytes([14,87,1,fuel,n,0,0,0])+b''.join(rows)
def frame(b):return struct.pack('<I',len(b))+b
def pack(ds):return b''.join(encode(t,v) for _,t,v in ds)
def declare(ds,name,args,t,v):
    ds.append((name,lower(bind('p',args,t)),lower(bind('l',args,v))))
    return C(len(ds)-1)
def num(i):
    return Z if i==0 else S(num(i-1))

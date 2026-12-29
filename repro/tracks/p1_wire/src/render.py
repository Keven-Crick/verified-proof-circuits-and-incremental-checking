"""Read actual accepted RPN bytes back into expressions. No proof search."""
import sys,os,struct
from terms import frame,encode
def pages(data):
    i=0;ps=[]
    while i<len(data):
        count=data[i+4]; addr={}
        for j in range(1,count+1):
            p=i+8*j
            k,x,*args=data[p:p+8]
            if k==13:
                t,v=[addr[m] for m in args if m]
                if encode(t,v,data[i+3])!=data[i:p+8]:raise ValueError('noncanonical')
                ps.append((t,v))
            else:addr[j]=(k,x) if k in (0,1,12) else (k,*(addr[m] for m in args if m))
        i+=8*(count+1)
    if not 1<=len(ps)<=16 or i!=len(data):raise ValueError('bad packet')
    return ps

def expr(e,h=0):
    k,*a=e
    if k==0:return ['Prop','Type','(Type 1)'][a[0]]
    if k==1:
        if a[0]>=h:raise ValueError('scope')
        return 'x'+str(h-1-a[0])
    if k==12:return 'd'+str(a[0])
    if k in (2,3):
        q,s=('∀',',') if k==2 else ('fun',' =>')
        return f'({q} (x{h} : {expr(a[0],h)}){s} {expr(a[1],h+1)})'
    if k==5:return 'Nat'
    if k==6:return 'Nat.zero'
    b=[expr(x,h) for x in a]
    if k==11:
        p,x,y,w,r=b
        return f'(@Eq.ndrec _ {x} {p} {r} {y} {w})'
    return '('+{4:'',7:'Nat.succ ',8:'@Nat.rec ',9:'@Eq ',10:'@Eq.refl '}[k]+' '.join(b)+')'

header="""import Init
set_option linter.unusedVariables false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
"""
def show(data,i):
    ns=f'Case{i}'
    yield 'namespace '+ns
    for j,(t,v) in enumerate(pages(data)):
        yield f'noncomputable def d{j} : {expr(t)} := {expr(v)}'
        yield f'#print axioms d{j}'
    yield 'end '+ns

def frames(path):
    with open(path,'rb') as f:
        while buf:=f.read(4):
            n,=struct.unpack('<I',buf)
            b=f.read(n)
            if n!=len(b):raise ValueError('truncated')
            yield b

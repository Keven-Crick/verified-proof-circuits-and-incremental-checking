"""Independent stdlib semantic replay. Tuple trees, newest-first context."""
from functools import lru_cache

class Stop(Exception):pass

def limit(c):raise Stop('I %s 0'%c)
def reject(c,j):raise Stop('R %s %s'%(c,j))

def decode(data):
    if not data:reject(20,0)
    if len(data)>32768:limit(5)
    result=[]
    pos=0
    while pos<len(data):
        page=len(result)
        if page==16:limit(5)
        at=page<<8
        head=data[pos:pos+8]
        if len(head)<8:reject(20,at)
        if head[:2]!=b'PW':reject(21,at)
        if head[2]!=1:limit(4)
        depth,n=head[3:5]
        if not 1<=depth<=96:limit(1)
        if n<3 or any(head[5:]):reject(21,at)
        pos+=8
        if pos+n*8>len(data):reject(20,at)
        roots=[];nodes={}
        for i in range(1,n+1):
            op,imm,*args,pad=data[pos:pos+8]
            pos+=8;j=at+i
            if op==254:reject(23,j)
            if op>13:limit(4)
            if (op==13)^(i==n):reject(22,j)
            if pad or (imm and op not in (0,1,12)):reject(24,j)
            k=[0,0,2,2,2,0,0,1,4,3,2,5,0,2][op]
            if len(roots)<k:reject(25,j)
            for l,r in enumerate(args):
                if l<k:
                    if not 0<r<i:reject(26,j)
                    if roots[l-k]!=r:reject(27,j)
                elif r:reject(24,j)
            if op==13:
                if len(roots)!=2:reject(25,j)
                result.append((depth,j,nodes[roots[0]],nodes[roots[1]]))
            else:
                nodes[i]=(op,imm) if op in (0,1,12) else (op,*(nodes[r] for r in args[:k]))
                if k:del roots[-k:]
                roots.append(i)
    return result

N=(5,);Z=(6,)
def fun(f,x):return (4,f,x)
def move(e,d,t=None,k=0):
    o=e[0]
    if o==1:
        i=e[1]
        if i<k:return e
        if i==k and t is not None:return move(t,k)
        return (1,i+d)
    if o in (0,5,6,12):return e
    return (o,*(move(v,d,t,k+(o in (2,3) and j==1)) for j,v in enumerate(e[1:])))

@lru_cache(maxsize=4096)
def size(e):
    return 1 if e[0] in (0,1,5,6,12) else 1+sum(map(size,e[1:]))

class Machine:
    def __init__(self):self.env=[]
    def fail(self,c):reject(c,self.at)
    def enter(self,n,e):
        if n<=0:limit(1)
        if not self.work:limit(2)
        if size(e)>4096:limit(3)
        self.work-=1
    def const(self,i):
        if i>=len(self.env):self.fail(2)
        return self.env[i]
    def wh(self,n,e):
        self.enter(n,e)
        n-=1
        if e[0]==12:return self.wh(n,self.const(e[1])[1])
        if e[0]==4:
            a=self.wh(n,e[1])
            if a[0]==3:return self.wh(n,move(a[2],-1,e[2]))
            return fun(a,e[2])
        if e[0]==8:
            _,p,w,f,x=e
            a=self.wh(n,x)
            if a==Z:return self.wh(n,w)
            if a[0]==7:return self.wh(n,fun(fun(f,a[1]),(8,p,w,f,a[1])))
            return (8,p,w,f,a)
        if e[0]==11:
            _,p,x,y,h,w=e
            a=self.wh(n,h)
            if a[0]==10:return self.wh(n,w)
            return (11,p,x,y,a,w)
        return e
    def normal(self,n,e):
        t=self.wh(n,e)
        if t[0] in (0,1,5,6,12):return t
        v=(t[0],*(self.normal(n-1,x) for x in t[1:]))
        if size(v)>4096:limit(3)
        return v
    def same(self,n,e,f,c):
        if e!=f and self.normal(n,e)!=self.normal(n,f):self.fail(c)
    def level(self,n,e):
        r=self.wh(n,e)
        if r[0]!=0:self.fail(3)
        return r[1]
    def domain(self,n,e):
        r=self.wh(n,e)
        if r[0]!=2:self.fail(4)
        return r[1:]
    def ty(self,n,e,c=()):
        self.enter(n,e);n-=1
        def want(v,t,code):self.same(n,self.ty(n,v,c),t,code)
        o=e[0]
        if o==0:
            if e[1]>2:self.fail(5)
            return (0,e[1]+1)
        if o==1:
            if e[1]>=len(c):self.fail(1)
            return move(c[e[1]],e[1]+1)
        if o==12:return self.const(e[1])[0]
        if o in (2,3):
            a=self.level(n,self.ty(n,e[1],c))
            t=self.ty(n,e[2],(e[1],)+c)
            if o==3:return (2,e[1],t)
            b=self.level(n,t)
            return (0,max(a,b) if b else 0)
        if o==4:
            s,t=self.domain(n,self.ty(n,e[1],c))
            want(e[2],s,6)
            return move(t,-1,e[2])
        if o==5:return (0,1)
        if o==6:return N
        if o==7:want(e[1],N,7);return N
        if o==8:
            _,p,w,f,x=e
            s,t=self.domain(n,self.ty(n,p,c))
            self.same(n,s,N,8);self.level(n,t)
            want(w,fun(p,Z),9)
            want(f,(2,N,(2,fun(move(p,1),(1,0)),fun(move(p,2),(7,(1,1))))),10)
            want(x,N,11)
            return fun(p,x)
        if o in (9,10):
            self.level(n,self.ty(n,e[1],c))
            if o==10:
                want(e[2],e[1],13)
                return (9,e[1],e[2],e[2])
            for v in e[2:]:want(v,e[1],12)
            return (0,0)
        if o==11:
            _,p,x,y,h,w=e
            a,t=self.domain(n,self.ty(n,p,c))
            self.level(n,t)
            want(x,a,14);want(y,a,14)
            want(h,(9,a,x,y),15);want(w,fun(p,x),16)
            return fun(p,y)
        raise ValueError(e)
    def run(self,data):
        try:
            for n,j,t,v in decode(data):
                self.at=j;self.work=100000
                self.level(n,self.ty(n,t))
                self.same(n,self.ty(n,v),t,17)
                self.env.append((t,v))
            return 'A 0 0'
        except Stop as e:return str(e)

if __name__=='__main__':
    import sys
    from render import frames
    for data in frames(sys.argv[1]):print(Machine().run(data))


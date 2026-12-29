"""Stdlib-only third checker and paired semantic controls."""
from reference import Machine
from terms import N,Z,R,E,encode,num,frame
from corpus.generate import rows,sat,verdict
from export import read_sat,unrow

def check(a):
    if not a or len(a)%124:return verdict(40,0)
    b=unrow(a)
    if b[0]!=15:return Machine().run(b)
    try:cs,ss=read_sat(b)
    except (StopIteration,RuntimeError):return verdict(43,0)
    if any(len(c)>32 for c in cs) or any(type(s)!=int and (len(s[0])>32 or len(s[1])>256) for s in ss):
        return verdict(-6,0)
    db=dict(enumerate(cs))
    fresh=len(cs)
    for j,s in enumerate(ss):
        if type(s)==int:
            if s not in db:return verdict(31,j)
            del db[s]
            continue
        c,hs=s
        dead=set(c)
        conflict=False
        for i in hs:
            if i not in db or conflict:return verdict(30,j)
            left=[x for x in db[i] if x not in dead]
            if len(left)>1:return verdict(30,j)
            if not left:conflict=True
            else:dead.add(-left[0])
        if not conflict:return verdict(30,j)
        if not c:return verdict(0,0) if j+1==len(ss) else verdict(33,j)
        db[fresh]=c
        fresh+=1
    return verdict(32,len(ss))

def pairs():
    for i in range(64):
        x=num(i)
        good=encode(E(x,x),R(x))
        bad=encode(E(x,num(i+1)),R(x))
        yield rows(good),rows(bad),verdict(17,bad[4])
        # The second CNF has the explicit all-true model.
        a,b=i+1,i+101
        steps=[([],[0,1,2])]
        yield rows(sat([[a],[-a,b],[-b]],steps)),rows(sat([[a],[-a,b],[b]],steps)),verdict(30,0)

def controls(folder):
    with open(folder+'/controls','wb') as out,open(folder+'/truth','w') as truth:
        for a,b,expected in pairs():
            assert check(a)=='A 0 0' and check(b)==expected
            out.write(frame(a)+frame(b))
            print('A 0 0',expected,sep='\n',file=truth)
if __name__=='__main__':
    import sys
    controls(sys.argv[1])

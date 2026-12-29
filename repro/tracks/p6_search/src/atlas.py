"""Exact bit-parallel exhaustive audit of weights.dat on all legal states, independent of tasks."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,'.')
from verify import readnet,check

def all_states(net):
    ls,ports=net
    # Arbitrary unselected rule encodings disappear after layer one.
    for j in range(24):
        for a in range(4):
            check(ls[0][4*j+a]==(-1,[(a,1),(38+a*24+j,1)]),'selection')
    for layer in [ls[0][96:]]+ls[1:]:
        for b,w in layer:
            check(all(not 38<=i<134 for i,_ in w),'ungated rule reads')
    stacks=[g for d in range(1,5) for g in itertools.product(range(8),repeat=d)]
    mask=(1<<len(stacks))-1
    cols=[sum(1<<k for k,g in enumerate(stacks) if len(g)>i and g[i]==j) for i in range(4) for j in range(8)]
    last=sum(1<<k for k,g in enumerate(stacks) if len(g)==1)
    full=sum(1<<k for k,g in enumerate(stacks) if len(g)==4)
    args=[p for d in range(3) for p in itertools.product(range(8),repeat=d)]
    def hot(seq):return [mask*int(i==j) for j in seq for i in range(8)]
    cases=0
    for a in range(6):
        for r,p in (itertools.product(range(8),args) if a<4 else [(0,())]):
            x=[int(i==a)*mask for i in range(6)]+cols+[0]*96
            if a<4:
                hdr=hot((r,)+p)
                x[38+a*24:38+a*24+len(hdr)]=hdr
            for l in ls:
                for b,w in l:
                    # Certify exact affine range, no hidden clipping to bits.
                    buckets={b:mask}
                    for i,sign in w:
                        y=x[i];nxt={}
                        for v,S in buckets.items():
                            if S&y:nxt[v+sign]=nxt.get(v+sign,0)|(S&y)
                            if S&~y:nxt[v]=nxt.get(v,0)|(S&~y)
                        buckets=nxt
                    check(max(buckets)<=1,'nonbinary activation')
                    x.append(buckets.get(1,0))
            codes=[0]*6
            if a>=4:
                codes[a-3]=mask;expected=cols
            else:
                match=cols[r]
                codes[0]=mask^match
                if len(p)==2:codes[3]=match&full
                valid=match^codes[3]
                if not p:codes[5]=valid&last
                codes[4]=valid^codes[5]
                pushed=(hot(p)+cols[8:]+[0]*8)[:32]
                expected=[(v&valid)|(o&~valid) for o,v in zip(cols,pushed)]
            check([x[i] for i in ports]==expected+codes,'universal transition')
            cases+=len(stacks)
    return dict(stack_count=len(stacks),rules=8*len(args),transitions=cases)
if __name__=='__main__':
    print(all_states(readnet(Path('weights.dat').read_text())))

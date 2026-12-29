"""Compile the universal PW6 transition function once, with no access to tasks."""
import json
from pathlib import Path
# input 0..5 actions, 6..37 packed goal stack, 38..133 rule triples
def compile_net():
    stages=[]
    start=134
    def layer():
        nonlocal start
        if stages: start+=len(stages[-1])
        stages.append([])
    def unit(*x,b=0,minus=()):
        row=[b]+[i+1 for i in x]+[-i-1 for i in minus]
        assert all(1<=abs(i)<=start for i in row[1:])
        stages[-1].append(row)
        return start+len(stages[-1])-1
    def AND(*x):return unit(*x,b=1-len(x))
    g=[list(range(6+8*i,14+8*i)) for i in range(4)]
    layer()
    gates=[[AND(a,38+a*24+j) for a in range(4)] for j in range(24)]
    full=unit(*g[3])
    layer()
    sel=[unit(*xs) for xs in gates]
    layer()
    eq=[AND(i,j) for i,j in zip(g[0],sel[:8])]
    p,q=unit(*sel[8:16]),unit(*sel[16:])
    layer()
    match=unit(*eq)
    space=unit(b=1,minus=[full])
    layer()
    # pop, replace, push
    pop=unit(match,minus=[p])
    rep=unit(match,p,b=-1,minus=[q])
    push=AND(match,q,space)
    overflow=AND(match,q,full)
    mismatch=unit(0,1,2,3,minus=[match])
    layer()
    reject=unit(mismatch,4,5,overflow)
    valid=unit(pop,rep,push)
    layer()
    paths=[]
    for i in range(4):
        for j in range(8):
            terms=[AND(reject,g[i][j])]
            if i<3:terms.append(AND(pop,g[i+1][j]))
            terms.append(AND(rep,(sel[8:16] if i==0 else g[i])[j]))
            terms.append(AND(push,(sel[8:16] if i==0 else sel[16:] if i==1 else g[i-1])[j]))
            paths.append(terms)
    layer()
    nxt=[unit(*x) for x in paths]
    layer()
    more=unit(*nxt[:8])
    layer()
    codes=[unit(mismatch),unit(4),unit(5),unit(overflow),AND(valid,more),unit(valid,minus=[more])]
    return dict(layers=stages,stack=nxt,code=codes)
def dump(net):
    # fixed sparse signed index layout; identical on both accelerators
    rows=[str(len(net['layers']))]
    for l in net['layers']:
        rows.append(str(len(l)))
        for u in l:rows.append(' '.join(map(str,[len(u)-1]+u)))
    rows.append(' '.join(map(str,net['stack']+net['code'])))
    return '\n'.join(rows)+'\n'
if __name__=='__main__':
    net=compile_net()
    Path('weights.dat').write_text(dump(net))
    print([len(i) for i in net['layers']])

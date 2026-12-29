"""Exploratory, fixed-history comparison and event tails. Input is the raw log."""
from pathlib import Path
import sys
def make():
    out=[]
    for m in 'qm':
        runs={}
        for line in Path('results/'+m+'.txt').read_text().splitlines():
            z=line.split()
            if z[0]=='BEGIN':
                id=z[1];arm=int(z[2]);runs[id,arm]=[]
            if z[0]=='T':runs[id,arm].append(z)
        ids=sorted(set(id for id,_ in runs))
        assert len(ids)==8
        out.append(m+' first continuation after same singleton action, all eight histories')
        for a in (0,1,4,5):
            elapsed=0;tokens=0
            for id in ids:
                t=runs[id,a]
                assert t[0][11:16]==runs[id,0][0][11:16]
                assert t[0][16:22]==runs[id,0][0][16:22]
                assert t[0][26]==runs[id,0][0][26]
                elapsed+=int(t[1][4]);tokens+=int(t[1][3])-1
            if a==0:ref=elapsed
            out.append(f'arm {a}, feedback {tokens}, sum ns {elapsed}, P0/time {ref/elapsed:.3f}')
        for k,arms in [(4,[2,6,7]),(8,[3,8])]:
            xs=[x for id in ids for a in arms for x in runs[id,a]]
            w=sum(float(x[5])>=1e5 for x in xs);h=sum(float(x[6])>=1e5 for x in xs)
            out.append(f'K{k} weighted >=100us {w}/{len(xs)}, inclusive >=100us {h}/{len(xs)}')
        for a in (0,2,3,6,7,8):
            xs=[x for id in ids for x in runs[id,a]]
            n=sum(int(x[12])>=4 for x in xs)
            wins=sum(int(x[12])>=4 and x[11]!=x[24 if a in (3,8) else 22] for x in xs)
            out.append(f'arm {a}, commits {n}, below top one {wins}, initial ns {sum(int(runs[id,a][0][4]) for id in ids)}')
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    s=make();p=Path('results/paired.txt')
    if sys.argv[1:]==['--generate']:p.write_text(s)
    else:assert s==p.read_text()

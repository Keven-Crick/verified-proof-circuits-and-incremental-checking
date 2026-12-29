"""Read only accepted frames. Expand each RUP derivation into ordinary Prop eliminations."""
import struct,sys
from pathlib import Path
from itertools import chain
from render import frames,header,show,pages
from corpus.generate import sat,rows

def unrow(a):
    b=b''.join(a[p+4:p+4+8*a[p]] for p in range(0,len(a),124))
    assert rows(b)==a
    return b

def read_sat(b):
    n,m=struct.unpack_from('<HH',b,4)
    words=iter(struct.iter_unpack('<BBHHH',b[8:]))
    cs=[];ss=[]
    for i in range(n+m):
        op,_,w,h,_=next(words)
        if op==20:
            ss.append(w)
            continue
        c=[(1 if s else -1)*(k+1) for _,s,k,_,_ in (next(words) for j in range(w))]
        hs=[next(words)[2] for j in range(h)]
        if i<n:cs.append(c)
        else:ss.append((c,hs))
    assert b==sat(cs,ss)
    return cs,ss

def lit(x):return ('¬ ' if x<0 else '')+f'p{abs(x)}'
def ty(c):return ' → '.join([lit(-x) for x in c]+['False'])

def contradiction(cs,ss,i):
    name='Unsat'+str(i)
    atoms=sorted({abs(x) for c in cs for x in c})
    yield f"theorem {name} ({' '.join(lit(x) for x in atoms)} : Prop)"
    db=cs.copy()
    for j,c in enumerate(cs):yield f'    (c{j} : {ty(c)})'
    yield '    : False :='
    for step in ss:
        if type(step)==int:
            assert db[step] is not None
            db[step]=None
            continue
        c,hs=step
        false={x:f'a{k}' for k,x in enumerate(c)}
        indent='  '
        if c:
            yield f"  let c{len(db)} : {ty(c)} := fun {' '.join(false.values())} =>"
            indent='    '
        for j,idx in enumerate(hs):
            clause=db[idx]
            residual=[x for x in clause if x not in false]
            app=' '.join([f'c{idx}']+[false.get(x,'u') for x in clause])
            if j==len(hs)-1:
                assert not residual
                yield indent+app
            else:
                x,=residual
                rhs=f'(fun (u : {lit(-x)}) => {app})'
                if x>0:rhs='Classical.byContradiction '+rhs
                yield indent+f'let h{j} : {lit(x)} := {rhs}'
                false[-x]=f'h{j}'
        db.append(c)
    assert db[-1]==[]
    yield '#print axioms '+name

def export(dest,output):
    counts=[0,0]
    files={}
    out=Path(output)
    with (Path(dest)/'pw').open() as verdicts,(Path(dest)/'pw.controls').open() as ctrl:
        packets=chain(frames(Path(dest)/'frames'),frames(Path(dest)/'controls'))
        for i,(a,line) in enumerate(zip(packets,chain(verdicts,ctrl),strict=True)):
            if line!='A 0 0\n':continue
            b=unrow(a)
            k=int(b[0]==15)
            shard=('Refute' if k else 'Term')+f'{counts[k]//(16 if k else 320):03}'
            if shard not in files:
                files[shard]=(out/(shard+'.lean')).open('w')
                files[shard].write(header)
            text=contradiction(*read_sat(b),i) if k else show(b,i)
            print(*text,sep='\n',file=files[shard])
            counts[k]+=1
    for f in files.values():f.close()
    with (out/'Study.lean').open('w') as f:
        for mod in ['Increment','Laws','Wire']+sorted(files):print('import',mod,file=f)
    print('Exported DTT and LRAT',*counts)
if __name__=='__main__':export(*sys.argv[1:])

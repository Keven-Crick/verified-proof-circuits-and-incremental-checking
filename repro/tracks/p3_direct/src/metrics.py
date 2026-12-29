"""Independent gate truth evaluation and graph inventory."""
from pathlib import Path
import hashlib,gzip,json
from collections import Counter
from corpus import examples,panel_ids
def check(a,s):
    if not a:raise ValueError(s)
R=Path('receipts')
def readw(raw):
    check(len(raw)==512,'length')
    mask=[]
    for i in range(32):
        row=raw[i*16:i*16+16]
        check(row[8:]==bytes.fromhex('8041803f004300bf'),'constants')
        u=[int.from_bytes(row[j:j+2],'little') for j in range(0,8,2)]
        check(all(w in (0,15744) for w in u),'down projection')
        t=[int(bool(w)) for w in u]
        expect={25:[0,1,1,1],26:[1,0,0,1],27:[1,1,0,0],28:[0,1,1,1],30:[0,0,0,0],31:[1,1,1,1]}.get(i,[0,0,0,1])
        check(t==expect,'truth')
        mask.append(t)
    return mask
def count(g,mask):
    st=[];height=0
    for b in g:
        if b in (32,33):st.append((b-32,0))
        else:
            check(b<32 and len(st)>=2,'arity')
            y,h=st.pop();x,k=st.pop()
            st.append((mask[b][2*x+y],1+max(h,k)))
    check(len(st)==1,'root')
    return st[0]
def metrics(raw,answers,panel):
    xs=list(examples(bytes.fromhex((R/'seed').read_text())))
    gate=readw(Path('weights/checker.bf16').read_bytes())
    rows=raw.split(b'\xff')
    check(len(rows)==len(xs)+1==len(answers)+1 and not rows.pop(),'records')
    check(b''.join(rows[i]+b'\xff' for i in panel_ids(xs))==panel,'panel')
    check(len(set(tuple(c.tokens) for c in xs[11:]))==len(xs)-11,'duplicate')
    stats={};ok=0
    for i,(g,c,z) in enumerate(zip(rows,xs,answers,strict=True)):
        y,h=count(g,gate)
        check(z==y==c.valid,('verdict',i,c.name,z,y,c.valid))
        ok+=y
        t=stats.setdefault(c.name,dict(n=0,inputs=0,hints=0,gates=0,levels=0,maxheight=0,maxinputs=0))
        t['n']+=1;t['inputs']+=len(c.tokens);t['hints']+=c.hints;t['gates']+=len(g)//2;t['levels']+=h
        t['maxheight']=max(t['maxheight'],h);t['maxinputs']=max(t['maxinputs'],len(c.tokens))
    return dict(classes=stats,total=len(rows),accepted=ok,bytes=len(raw),digest=hashlib.sha256(raw).hexdigest())
if __name__=='__main__':
    raw=Path('cases.wire').read_bytes()
    m=metrics(raw,(R/'answers').read_bytes(),Path('panel.wire').read_bytes())
    (R/'graphs.gz').write_bytes(gzip.compress(raw,compresslevel=4,mtime=0))
    (R/'metrics.json').write_text(json.dumps(m,indent=1)+'\n')
    print(m['total'],m['accepted'],m['bytes'],flush=True)

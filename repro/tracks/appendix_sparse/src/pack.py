"""Construct the indexed image strictly from the archived group parameters."""
from pathlib import Path as P
import hashlib,struct,gzip,json
def sha(x):return hashlib.sha256(x).hexdigest()
def need(t,s):
    if not t:raise ValueError(s)
D=P("data")
def pack():
    p=(D/'weights/checker.bf16').read_bytes()
    A=list(struct.iter_unpack('<8H',p))
    need(len(A)==32,'words')
    rows=[(j,A[0][7]) for j in range(8192)]+[(6180,0xc280)]*3
    rows += [(4+i,w[6]) for i,w in enumerate(A) for _ in range(8)]
    rows += [(j//2 if j<4 else 2+(j%2),w[4+(j>=4)]) for w in A for _ in range(8) for j in range(8)]
    offsets=[]
    for i,w in enumerate(A):
        offsets.append(len(rows))
        rows.extend((4*e+j,z) for e in range(8) for j,z in enumerate(w[:4]) if z)
    offsets.extend((len(rows),0))
    need(len(rows)==10819 and all(z for _,z in rows),'image')
    return struct.pack('<16I34H',0x50535753,1,43408,2048,4,256,512,8,32,4,10819,8192,8195,8451,10499,41,*offsets)+b''.join(struct.pack('<HH',*x) for x in rows)
def gen():
    P('out').mkdir(exist_ok=True);p=pack();P('out/checker.swsp').write_bytes(p)
    w=gzip.decompress((D/'receipts/graphs.gz').read_bytes())
    P('out/all.wire').write_bytes(w)
    meta=json.loads((D/'receipts/metrics.json').read_text())
    need(len(p)==43408 and w.count(255)==118283 and sha(w)==meta['digest'],'frozen')
    from sys import path
    path.insert(0,'data/src')
    from corpus import examples
    xs=examples(bytes.fromhex((D/'receipts/seed').read_text()))
    groups={}
    for j,(x,f) in enumerate(zip(xs,w[:-1].split(b'\xff'),strict=True)):
        if x.name in ['identity','illtyped','composition','higher','rup']:
            groups.setdefault(x.name,[]).append((j,x.hints,f))
    for k,z in groups.items():
        P('out/'+k+'.wire').write_bytes(b''.join(v[2]+b'\xff' for v in z))
        P('out/'+k+'.json').write_text(json.dumps([list(v[:2]) for v in z]))
    print(sha(p),len(p),len(w))
if __name__=='__main__':gen()

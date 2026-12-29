"""PW-Cert 1. 50 signed-invariant capability ports, fixed integer ReLU proof net."""
import json,struct,os,hashlib,random
from pathlib import Path as P
import pwref
W=1536
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return json.dumps(v,allow_nan=False,sort_keys=True,separators=(',',':')).encode()
def get(f):
    b=P(f).read_bytes();x=json.loads(b);need(enc(x)==b,'json');return x
def save(f,x):P(f).write_bytes(enc(x))
def need(q,r='invariant'):
    if not q:raise ValueError(r)
def proof(a,b,i):
    # canonical PW-Kernel ABI v1. Nat.rec (fun _ => Nat) a (fun _ r => succ r) b = i
    rows=[]
    def node(op,*args):
        rows.append(bytes([op,0,*args]+[0]*(6-len(args))));return len(rows)
    def num(x):
        k=node(6)
        for _ in range(x):k=node(7,k)
        return k
    def nat():return node(5)
    lhs_type=nat();mot=node(3,nat(),nat());zero=num(a)
    step=node(3,nat(),node(3,nat(),node(7,node(1))))
    y=num(b);rec=node(8,mot,zero,step,y)
    eq=node(9,lhs_type,rec,num(i));pf=node(10,nat(),num(i))
    n=node(13,eq,pf)
    body=bytes([80,87,1,96,n,0,0,0])+b''.join(rows)
    return body,32+8*rec
def packet(i,a,b):
    c,_=proof(a,b,i)
    h=b'PWC1'+bytes([1,i,a,b,1,a,0,b,0,1,1,1,0,0,0,1])+bytes(12)
    need(len(h+c)<=W,'capacity');return (h+c).ljust(W,b'\0')
def canonical(i):return packet(i,i-i//3,i//3)
def packet_id(i):return 'packs/%02d.pw-cert'%i
def audit_wire(p):
    need(len(p)==W,'frame');i,a,b=p[5:8];need(1<=i<=50 and max(a,b)<=50,'domain')
    need(p==packet(i,a,b),'grammar')
    body=p[32:32+8*(p[36]+1)]
    need(pwref.Machine().run(body)=='A 0 0','kernel')
    need(i==a+b,'index')
    return i
def write_bank():
    base=[packet(i,0,i) for i in range(51)]
    deltas=[]
    for a in range(51):
        di=[x-y for x,y in zip(packet(50,a,50-a),base[50])]
        rec=proof(0,50,50)[1]
        di[rec+3]=0;di[rec+4]=0
        deltas.append(di)
    mask=[]
    for i in range(51):
        rec=proof(0,i,i)[1];u=[0]*W;u[rec+3]=1;u[rec+4]=1;mask.append(u)
        for a in range(i+1):
            p=packet(i,a,i-a)
            need(all(x+y+z*a==r for x,y,z,r in zip(base[i],deltas[a],u,p)),'template')
    net=b''.join(struct.pack('<%dh'%W,*v) for v in base+deltas+mask)
    P('packs/grammar.i16').write_bytes(net)
    ps=[];roots={}
    for i in range(1,51):
        p=canonical(i);need(audit_wire(p)==i,'kernel')
        P(packet_id(i)).write_bytes(p);ps.append(p)
        roots[str(i)]=sha(b''.join(ps)+bytes((50-i)*W))
    P('packs/policy.u8').write_bytes(b''.join(ps))
    save('packs/manifest.json',dict(roots=roots,policy=sha(b''.join(ps)),net=sha(net),
         files=[sha(z) for z in ps],format=1))
def cases():
    # Class labels determine analysis only and are never provided to the admission kernel.
    rng=random.Random(250604)
    for i in range(1,51):yield 'original',i,canonical(i)
    for i in range(1,51):
        p=canonical(i);a,b=p[6:8];n=8*(p[36]+1)
        for j in range(32):
            q=bytearray(p)
            if j<8:label='network';off=8+rng.randrange(12)
            elif j<16:label='bytecode';off=32+rng.randrange(n)
            elif j<20:label='header';off=rng.choice([0,1,2,3,4,5,6,7,20,25,29,31])
            elif j<23:label='padding';off=rng.randrange(32+n,W)
            elif j<26:
                yield 'bad equation',i,packet(i,a-1,b);continue
            elif j<28:
                yield 'valid alternative',i,packet(i,a-1,b+1);continue
            elif j<30:
                yield 'other slot',i,canonical(i%50+1);continue
            elif j==30:
                yield 'foreign certificate',i,p[:32]+canonical(i%50+1)[32:];continue
            else:
                yield 'stale capability',i,canonical(i%50+1)[:32]+p[32:];continue
            q[off]^=1<<rng.randrange(8);yield label,i,bytes(q)
def attacks():
    rows=list(cases())
    raw=b''.join(struct.pack('<I',i)+p for tag,i,p in rows)
    P('packs/trials.bin').write_bytes(raw)
    return raw
if __name__=='__main__':
    write_bank();print('authorized',len(attacks()),get('packs/manifest.json')['net'])

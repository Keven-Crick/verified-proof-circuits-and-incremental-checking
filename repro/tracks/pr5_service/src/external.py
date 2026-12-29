from pathlib import Path
import os,sys,hashlib,json,re
from render import lrat,dtt
W=Path(os.environ['W'])
def require(x):
 if not x:raise ValueError('external')
def build(actual=False):
 seed=(W/'truth').read_bytes()
 if actual:
  data=Path('results/lean.bin').read_bytes()
  require(len(data)==8*len(seed));seed=data[::8]
 shards=[['import Init','set_option linter.unusedVariables false'] for _ in range(32)]
 ids=[]; rec=[]
 for j,(v,s) in enumerate(zip(seed,open(W/'input'),strict=True)):
  if v:continue
  q,e,go,n,*xs=map(int,s.split());l=xs[:n];d=xs[n:]
  require(l[:2]==[248040,1] and d[:2]==[248040,0])
  ids.append(j)
  a=shards[j%32]
  a.extend([lrat(l[2:],'L'+str(j)),dtt(d[2:],'T'+str(j)),f'#print axioms L{j}',f'#print axioms T{j}'])
 require(len(ids)==10002)
 for i,a in enumerate(shards):
  x='\n'.join(a)+'\n';p=Path(f'lean/Ext{i}.lean')
  if actual:
   require(x==p.read_text())
   lines=(W/f'Ext{i}.log').read_text().splitlines()
   for line in lines:
    if 'depends on axioms:' in line:
     require(set(re.findall(r'[\w.]+',line.split('[')[-1]))<=set(['propext','Classical.choice','Quot.sound']))
    else:require('does not depend on any axioms' in line)
   require([line.split("'")[1] for line in lines]==[k+str(j) for j in ids if j%32==i for k in ['L','T']])
  else:p.write_text(x)
  rec.append(dict(shard=i,sha256=hashlib.sha256(x.encode()).hexdigest(),pairs=(len(a)-2)//4))
 if actual:
  Path("results/external.log").write_bytes(b"".join((W/f"Ext{i}.log").read_bytes() for i in range(32)))
  Path('results/external.json').write_text(json.dumps(rec,sort_keys=True)+'\n')
  print('Bound',len(ids),'accepted packets to',2*len(ids),'external checked declarations')
if __name__=='__main__':build('bind' in sys.argv)

"""Executable negative campaign outside the held-out sample. No untrusted images are published."""
from pathlib import Path
import subprocess,os,json,struct
def need(b,msg):
 if not b:raise ValueError(msg)
def damage():
 for pos in range(45):yield pos,1<<(pos%8)
 for i in range(32):
  yield 45+16*i,1
  yield 45+16*i+13,8
  yield 557+9*i,4
  yield 557+9*i+8,128
def boundary():
 # A valid contradiction of two units, paired with the identity on P0.
 l=[248040,1,2,1,0,1,1,0,0,131073]
 d=[248040,0,16,0,0,256,0]
 for i in range(2):
  def frame(a,b,e=0,c=1):
   return [i,e,c,len(a)]+a+b
  for e in [0,511,512,513]:
   yield frame(l,d,e),0 if e<512 else 2
   yield frame(l,d[:-1]+[1],e),1 if e<512 else 2
  yield frame(l,d,c=0),3
  yield frame(l,d,c=2),4
  for j in range(len(l)):yield frame(l[:j],d),4
  for j in range(len(d)):yield frame(l,d[:j]),4
  for j in range(16):
   yield frame(l,[248040,0,18+17*j,279+(j+1)%16]),1
   yield frame(l[:-1]+[131074+j],d),1
   yield frame(l,d+[j]),4
  yield frame(l,d+[0]*255),4
  big=[248040,1,1,64]+[0]*64+[0,0,0,0,0,131072]
  yield frame(big,d),2
def campaign():
 w=Path(os.environ['W']); base=w/'damaged'
 (base/'weights').mkdir(parents=True,exist_ok=True)
 q='weights/qwen4.pw7';m='weights/glimmer.pw7'
 original=Path(q).read_bytes()
 (base/m).write_bytes(Path(m).read_bytes())
 path=base/'panel';path.write_text(''.join(' '.join(map(str,x))+'\n' for x,v in boundary()))
 progs=[[str(w/'runner'),q,m,str(path),str(base/'cpp')],[str(w/'run'),'run',str(path),str(base/'lean')]]
 for cmd in progs:
  subprocess.run(cmd,check=True)
 data=(base/'cpp').read_bytes()
 need(data==(base/'lean').read_bytes(),'boundary mismatch')
 expect=list(boundary())
 need(len(data)==8*len(expect),'boundary size')
 for (record,y),(v,seen,latched,p,n) in zip(expect,struct.iter_unpack('<4BI',data),strict=True):
  need((v,latched,p)==(y,255 if y==0 else 73,record[0]) and seen==(255 if y in [0,3] else 0),(record,y,v))
  if v==2 and record[1]<512:need(n>15748,'overflow guard')
 mutations=[]
 for j,(pos,bit) in enumerate(damage()):
  a=bytearray(original);a[pos]^=bit;mutations.append(a)
 mutations.extend([original[:-1],original+b'\0',b'',Path(m).read_bytes()])
 for dest in ['cpp','lean']:(base/dest).unlink()
 for j,x in enumerate(mutations):
  (base/q).write_bytes(x)
  for m_id,cmd in enumerate(progs):
   p=subprocess.run(cmd,cwd=base,capture_output=True)
   expect_msg=b'bad image or execution invariant' if m_id==0 else (b'profile' if x[4:5]!=b'\4' else b'invalid weight bytes')
   err=p.stderr+p.stdout
   need(p.returncode==(2 if m_id==0 else 1) and expect_msg in err and b'Sanitizer' not in err and
        not Path(cmd[-1]).exists(),(j,m_id,p.returncode,err[:200]))
 Path('results/boundary.bin').write_bytes(data)
 z=dict(images=len(mutations),loader_rejections=2*len(mutations),boundary_pairs=len(expect),
        longest=max(x[-1] for x in struct.iter_unpack('<4BI',data)))
 Path('results/rejections.json').write_text(json.dumps(z,sort_keys=True)+'\n')
 print(z)
if __name__=='__main__':campaign()

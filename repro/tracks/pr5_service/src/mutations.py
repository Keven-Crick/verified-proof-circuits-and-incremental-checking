"""Line-paired closed Lean claims, successful partners and failing replacements."""
from pathlib import Path
import subprocess,os,json,re
def corpus():
 a=[]
 def pair(g,x,y,z):
  a.append(dict(group=g,good=x+' = '+str(y),bad=x+' = '+str(z),line=5+len(a)))
 def n(g,x,y):pair(g,x,y,y+1)
 def b(g,x,y):pair(g,x,str(y).lower(),str(not y).lower())
 for i,y in enumerate([2048,4,32,8,30,127,124,33,43,0,0,0,16256,15872,17152,17536,16,8,511,15748]):
  n('image',f'u16 pinned {i}',y)
 for s,k in [('qwen4',4),('glimmer',15)]:
  n('image',f'((compileUnified .{s}).data[4]?.getD 0).toNat',k)
 for i in [0,1,2,3,4]:
  # Mistagged profile, truncated image and damaged magic.
  pair('image',f'(decodeImage ⟨#[80,87,55,1,{i}]⟩).isSome','false','true')
 for i,y in [(0,0),(1,1),(4,4),(6,8),(7,12),(8,0),(11,-3),(12,-4),(15,-12)]:
  pair('formats',f'PW.twice {i}',f'({y})',f'({y+1})')
 for k,v in [(16,64),(48,1024),(49,1152)]:
  pair('formats',f'PW.nv 4 {k}',f'some {v}',f'some {v+1}')
 for i in [127,128,255]:pair('formats',f'PW.scale {i}','none','some 0')
 for x,y in [('PW.code 1 (-134)',0),('PW.code 3 (-134)',2),('PW.code 511 119',32640),
             ('PW.readNat 257',256),('PW.readNat 259',260)]:
  n('formats',x,y)
 for i,j in [(1,255),(256,0),(256,255),(256,254),(1,0),(128,127),(2,128),(255,1)]:
  n('RAM',f'store {i} {j}',j+1)
  n('RAM',f'paired (store {i} {j})',j)
 for x,y in [(16777217,16777216),(16777219,16777220),(8589934336,8589934592),(8589934335,8589934080)]:
  n('RAM',f'r32 {x}',y)
 for o,u,v,y in [('same',1,0,0),('either',0,1,1),('invert',0,1,1),('clash',1,0,0),('pass',0,0,1),('fail',1,1,0)]:
  b('logic',f'Direct.truth .{o} {str(bool(u)).lower()} {str(bool(v)).lower()}',bool(y))
 for x,y in [('Direct.L.validate (Direct.L.db [[]]) (.finish (.clash 0))',True),
             ('Direct.L.validate (Direct.L.db []) (.finish (.clash 0))',False),
             ('Direct.D.infer [] .zero .nat',True),('Direct.D.infer [] (.var 0) .nat',False),
             ('Direct.D.infer [] (.lam (.var 0)) (.arr .nat .nat)',True),
             ('Direct.D.infer [] (.lam (.var 1)) (.arr .nat .nat)',False),
             ('(unframe [0,0,1,0]).isSome',False)]:
  b('logic',x,y)
 for x,y in [('published ⟨.Reject,8,255⟩ 73',73),('published ⟨.Inconclusive,7,255⟩ 73',73),
             ('published ⟨.Abort,9,255⟩ 73',73),('published ⟨.Frame,0,0⟩ 73',73),
             ('published ⟨.Accept,1,255⟩ 73',255),('port pinned ⟨32705,65535,65408⟩ 0',0),
             ('port pinned ⟨0,1,2⟩ 255',255),('S5.second 20',181),('S5.second 21',180),
             ('ratio32 187',10780673),('ratio32 188',10780672),
             ('PW.code (ratio32 188) (-27)',15780),('PW.code (ratio32 187) (-27)',15781),
             ('PW.nibble 91 0',11),('PW.nibble 90 0',10)]:
  n('interface',x,y)
 for e in [0,511,512,513]:
  for s in [False,True]:
   b('interface',f'threshold {str(s).lower()} {e}',abs((0 if s else 1024)-e)<=512)
 return a
if __name__=='__main__':
 a=corpus()
 for k,name in [('good','Good'),('bad','Damaged')]:
  p=Path(os.environ['W'])/'tmp'/(name+'.lean')
  lines=['import All','open Unified','set_option maxRecDepth 10000','set_option maxHeartbeats 3000000']
  lines.extend('example : '+item[k]+' := by decide +kernel' for item in a)
  p.write_text('\n'.join(lines)+'\n')
  r=subprocess.run(['lean','-DElab.async=false','-j1','-DwarningAsError=false','-DmaxErrors=1000',str(p)],
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  loc=sorted(map(int,re.findall(name+r'\.lean:(\d+):\d+: error',r.stdout)))
  ok=(not r.returncode and not loc) if k=='good' else (r.returncode!=0 and
     loc==[t['line'] for t in a] and r.stdout.count('is false')==len(a))
  if not ok:print(r.stdout[-950:]);raise ValueError((k,len(loc),len(a)))
  print(k,len(a),len(loc))
 Path('results/mutations.json').write_text(json.dumps(a,sort_keys=True,indent=1)+'\n')

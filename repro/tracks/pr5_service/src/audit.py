"""Rebuild the list of all named theorems and check every axiom receipt."""
from pathlib import Path
import re,os,subprocess
def need(x,msg):
 if not x:raise ValueError(msg)
def names():
 out=[]
 for p in sorted(Path('lean').glob('*.lean')):
  if re.fullmatch('Ext[0-9]+',p.stem):continue
  ns=[]
  for l in p.read_text().splitlines():
   l=l.split('--')[0].strip()
   need(not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|Mathlib)\b',l),str(p)+l)
   if l.startswith('namespace '):ns.append(l.split()[1])
   if l.startswith('end ') and ns:need(ns.pop()==l.split()[1],str(p))
   if re.search(r'\btheorem\b',l):
    m=re.match(r'(?:@\[.*?\] )?theorem (\S+)',l)
    need(m,str(p)+l)
    out.append('.'.join(ns+[m[1]]))
  need(not ns,str(p))
 need(len(set(out))==len(out)>120,'theorem names')
 return out
def check(t):
 rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",t,re.M)
 expected=names()
 need([r[0] for r in rows]==expected,(len(rows),len(expected)))
 for n,a in rows:
  need(set(a.replace(',',' ').split())<={'propext','Classical.choice','Quot.sound'},n)
 return len(rows)
if __name__=='__main__':
 p=Path(os.environ['W'])/'tmp'/'Audit.lean'
 p.write_text('import All\n'+''.join('#print axioms '+n+'\n' for n in names()))
 t=subprocess.check_output(['lean','-DElab.async=false','-j1',str(p)],text=True)
 Path('results/axioms.log').write_text(t)
 print('axioms audited',check(t))

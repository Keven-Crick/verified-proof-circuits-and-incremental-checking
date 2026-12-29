"""Repeat actual theorem proof bodies on separately perturbed statements.
Compile controls first. Require rejection inside each original proof body.
Run in remote scratch from the directory containing the checked oleans."""
from pathlib import Path
import subprocess,re,hashlib
CASES=[
('Sparse','ordered','pack r','pack []'),
('Sparse','projected','dot mac x r s','dot mac x r (s+1)'),
('Sparse','mixer','mix v = v','mix v = v+1'),
('Sparse','route','e/8 = op','e/7 = op'),
('Sparse','sizeEight','length = 8','length = 9'),
('Sparse','separates','f < score','f > score'),
('Sparse','bounded','e < 256','e < 255'),
('Sparse','equalMass','op e = 1','op e = 2'),
('Sparse','normEight','mass op = 8','mass op = 7'),
('Sparse','normalized','(1,8)','(1,7)'),
('Sparse','outside','op e = 0','op e = 1'),
('Sparse','oneHot','2*x+y','x+2*y'),
('Sparse','oneHot','then 16','then 15'),
('Sparse','contract','2*x+y','2*y+x'),
('Sparse','direct','2*x+y','2*x+y+1'),
('Sparse','streams','patch s (w (2*x+y)) i j','patch s (w (2*x+y)) i (j+1)'),
('Sparse','preserve','i < 3','i < 4'),
('Sparse','preserve','j ≠ 41','j ≠ 40'),
('Sparse','ties','length = 8','length = 7'),
('Sparse','whole','sparse w) c < 2','sparse w) c < 1'),
('Registers','put','d < 64','d ≤ 64'),
('Registers','lastTwo','%4 = 2*a+b','%4 = 2*b+a'),
('Registers','lastTwo','/ 4 = x','/ 3 = x'),
('Registers','replace','push x v','push x a'),
('Registers','replaceBound','(d+1)','d'),
('Registers','ballot','op/8 < 4','op/8 < 3'),
('Registers','ballot','< 32 ∧','< 31 ∧'),
('Registers','ballot','= 4*op+','= 3*op+'),
('Registers','reduce','b % 4','b % 3'),
('Tape','bit','a < 2','a < 1'),
('Tape','safe','v < 2','v < 1'),
('Tape','emit','(d+1)','(d+2)'),
('Tape','recover','c 0 ∧','c 63 ∧'),
('Tape','iffDense','8192','256'),
('Tape','wire','8192','1')]
def create(bad):
    source='prelude\nimport Tape\nopen SWSP SWSP.Registers SWSP.Tape\n'
    spans=[]
    for i,(unit,name,old,new) in enumerate(CASES):
        f=Path(unit+'.lean').read_text()
        declaration=f[f.index('theorem '+name+' '):].split('\n\n')[0]
        statement,proof=declaration.split(' :=',1)
        if statement.count(old)!=1:raise ValueError((i,name,old,statement))
        source+=f'namespace Test{i}\n'
        source+=(statement.replace(old,new) if bad else statement)+' :='
        start=source.count('\n')+1
        source+=proof+'\n'
        spans.append((start,source.count('\n')))
        source+=f'end Test{i}\n\n'
    return source,spans
def step(bad):
    s,spans=create(bad)
    Path('Altered.lean').write_text(s)
    f=subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=false','Altered.lean'],
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print('alter',bad,hashlib.sha256(s.encode()).hexdigest(),'status',f.returncode,flush=True)
    print(f.stdout)
    if not bad:
        if f.returncode or 'error:' in f.stdout:raise ValueError('clean copies')
        return
    es=re.findall(r'^Altered\.lean:(\d+):\d+: error:(.*)',f.stdout,re.M)
    if f.returncode!=1 or len(es)!=f.stdout.count('error:'):raise ValueError('bad invocation')
    if any(not any(l<=int(ln)<=r for l,r in spans) or re.search('unknown identifier|unexpected token|parser|timeout|heartbeat|stack overflow|failed to synthesize',msg,re.I) for ln,msg in es):
        raise ValueError('unexpected diagnostic')
    for j,(l,r) in enumerate(spans):
        if not any(l<=int(n)<=r for n,_ in es):raise ValueError(('mutant passed',j,CASES[j]))
        print('REJECT',j,l,r,*CASES[j])
    print('PASS localized statement edits',len(spans))
if __name__=='__main__':
    step(False)
    step(True)

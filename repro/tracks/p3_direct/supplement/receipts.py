"""Rebind receipts to the exact frame order and the deterministic external printer."""
from pathlib import Path
import hashlib,sys,subprocess,os,re,json
from cost import report
sys.path.insert(0,'src')
from corpus import examples,panel_ids
R=Path('receipts')
def need(x): 
    if not x:raise ValueError('supplemental check failed')
def digest(x):return hashlib.sha256(x).hexdigest()
need(Path.cwd().name.startswith('kc-pws3.') and Path.cwd().parent==Path('/tmp'))
need(json.loads((R/'cost.json').read_text())==report())
m=(R/'supplement.log').read_text()
need('FRESH_PASS' in m and 'replaying Independent with --fresh' in m)
for k in ['D.direct','D.propSound','L.byHints','L.direct','finalBridge','arbitraryProps']:
    s=[s for s in m.splitlines() if s.startswith("'Direct."+k+"' ")]
    need(len(s)==1 and s[0].endswith(('[propext, Classical.choice]','[propext, Classical.choice, Quot.sound]')))
p=digest(Path('prereg.sha256').read_bytes())
a=(R/'freeze.log').read_text();b=(R/'draw.log').read_text()
need(p in a and p in b and digest((R/'seed').read_bytes()) in b and a.splitlines()[1]<b.splitlines()[0])
xs=list(examples(bytes.fromhex((R/'seed').read_text())))
lines=[' '.join(map(str,x.tokens))+'\n' for x in xs]
Path('cases').write_text(''.join(lines))
panel=''.join(lines[i] for i in panel_ids(xs))
trial=(R/'trial.log').read_text()
for k in [trial,(R/'external.log').read_text()]:
    need(digest(Path('cases').read_bytes())+'  cases' in k)
need(digest(panel.encode())+'  panel' in trial)
need(digest(Path('panel.wire').read_bytes())+'  panel.wire' in trial)
subprocess.run([sys.executable,'src/external.py'],check=True)
n=0
for line in (R/'batch.sha256').read_text().splitlines():
    h,name=line.split('  ',1)
    need(digest(Path(name).read_bytes())==h)
    n+=sum(s.startswith(('theorem proof','def proof')) for s in Path(name).read_text().splitlines())
need(n==10762)
print('independent reference, phase order, costs, frames and external module hashes PASS')

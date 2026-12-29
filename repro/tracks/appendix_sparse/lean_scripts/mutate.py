"""A localized wrong result or hypothesis per line. Decision failures only."""
from pathlib import Path as P
import subprocess,re
rows=['prelude','import Sparse','open SWSP','def bit (n : Nat) := if n = 3 then 1 else 0']
for i in [0,1,7,15,24,31]:
    for claim in [f'mix {i+1} = {i}', f'mass {i} = 7',
                  f'numer {i} {8*i} = 0',f'score {i} {8*i+8} = 128',
                  f'sw 1 1 3 = {i%7}',f'down bit 1 1 = 0',
                  f'layer bit 1 1 {i} = 0',
                  f'patch (fun _ _ => {i}) 1 2 41 = {i+1}',
                  f'hc (fun _ _ => {i}) 1 3 41 = {i}',
                  f'dot mac (fun _ => 1) (pack [⟨0,0⟩,⟨1,{i+1}⟩]) 0 = {i}']:
        rows.append('example : '+claim+' := by decide')
P('Bad.lean').write_text('\n'.join(rows)+'\n')
r=subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=false','Bad.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(r.stdout)
lines=re.findall(r'Bad\.lean:(\d+):\d+: error: Tactic .decide. proved',r.stdout)
if r.returncode!=1 or sorted(map(int,lines))!=list(range(5,65)) or r.stdout.count('error:')!=60:raise ValueError('wrong failure')
print('PASS 60 false propositions at 5..64')

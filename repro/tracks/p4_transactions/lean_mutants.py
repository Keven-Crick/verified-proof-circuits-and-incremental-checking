from pathlib import Path
import subprocess,re
lines=['prelude','import Admission','open ProofWeight PWCert','def allOn : Bank := fun _ => true','def allOff : Bank := fun _ => false']
for n in range(1,6):
    s=f'(S.mk ({n},1) 0 ({n+n},1) 1)'
    a=f'(Step.mk 0 ({n},1) {n} false ({n+n},1))'
    b=f'(Step.mk 0 ({n},1) {n} false ({n+n+1},1))'
    for e in (f'incr allOn {s} {a} = none',f'incr allOff {s} {a} = some {s}',
              f'incr allOn {s} {b} = some {s}',f'(rollback (beginTx allOn {s} {a})).n = 1',
              f'(commit (beginTx allOn {s} {b})).n = 1',f'(commit (beginTx allOn {s} {a})).n = 0',
              f'full allOn {s} [{a},{a}] = some {s}',f'(jump {50+n} ({n},1)).2 = 1'):
        lines.append('example : '+e+' := by decide')
for j in range(1,6):
    i=j+1
    for e in (f'gate {i} = 1', f'neural (weights {j} 1) 1 1 = ({i},1)',
              f'remove (install PWCert.empty {i} [1]) {i} {i} = some [1]',
              f'install (install PWCert.empty {i} [1]) {i} [2] {i} = some [1]',
              f'admitPackage (fun _ => true) (Pkg.mk {i+1} {j} 1 (weights {j} 1) ({j},1,{i+1})) = Decision.accepted',
              f'admitPackage (fun _ => true) (Pkg.mk {i} {j} 1 (weights {j} 2) ({j},1,{i})) = Decision.accepted',
              f'admitPackage (fun _ => true) (Pkg.mk {i} {j} 1 (weights {j} 1) ({j},1,0)) = Decision.accepted',
              f'admitPackage (fun _ => false) (Pkg.mk {i} {j} 1 (weights {j} 1) ({j},1,{i})) = Decision.accepted'):
        lines.append('example : '+e+' := by decide')
Path('Bad.lean').write_text('\n'.join(lines)+'\n')
r=subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=false','Bad.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(r.stdout)
bad=re.findall(r'Bad\.lean:(\d+):\d+: error: Tactic .decide. proved',r.stdout)
if r.returncode!=1 or sorted(map(int,bad))!=list(range(6,len(lines)+1)) or r.stdout.count('error:')!=len(lines)-5:raise ValueError('unexpected failure')
print('PASS',len(bad),'false by decision at lines 6 through',len(lines))

import subprocess,re
from pathlib import Path
s=Path('Batch.lean').read_text()
edits=[
('g == r.goal','g != r.goal'), # must break transfer
('length ≤ 4 then','length ≤ 5 then'),
('if b then some a','if !b then some a'),
('if b then some a','if true then some a'),
('if b then some a','if false then some a'),
('if b then some a','if b then some (a+1)'),
('else pick xs','else some a'),
('else pick xs','else none'),
('| [] => none\n  | (a,b)','| [] => some 0\n  | (a,b)'),
('pick (xs.map','pick (xs.reverse.map'),
('(a,ok s a)','(a,!ok s a)'),
('(a,ok s a)','(a,ok s 0)'),
('(a,ok s a)','(0,ok s a)'),
('xs.filter (ok s)','xs.filter (fun a => !(ok s a))'),
('xs.filter (ok s)','xs.filter (fun _ => true)'),
('xs.filter (ok s)','xs.filter (fun _ => false)'),
('if ok s a then some a','if ok s a then none'),
('else serial s xs','else some a'),
('getD s','getD {s with history := []}'),
('getD s','getD {s with stack := []}'),
('| none => s\n','| none => {s with rules := []}\n'),
('| some a => transact s a','| some a => transact s 0'),
('| some a => transact s a','| some a => s'),
('= some (execute s xs)','= some s'),
('stack := r.pre ++ gs','stack := gs'),
('stack := r.pre ++ gs','stack := r.pre'),
('stack := r.pre ++ gs','stack := []'),
('play (execute s xs) rest','play {s with stack := []} rest'),
('ValidStep s a := by','ValidStep s (a+1) := by'),
('invariant t := by','invariant s := by')]
# Compare error spans to the mutant namespace and require a mathematical proof failure.
lines=['import Init']; ranges=[]
for i,(old,new) in enumerate(edits):
    assert old in s
    z=s.replace(old,new,1).replace('PW','Mut'+str(i))
    start=len(lines)+1
    lines.extend(l for l in z.splitlines() if not l.startswith(('import','#print')))
    ranges.append((start,len(lines)))
Path('Damage.lean').write_text('\n'.join(lines)+'\n')
r=subprocess.run(['lean','-DElab.async=false','-j1','-DmaxErrors=500','Damage.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
assert r.returncode==1
Path('damage.log').write_text(r.stdout)
errors=re.findall(r'Damage.lean:(\d+):\d+: error[^:]*: ([^\n]*)',r.stdout)
assert errors and not any(x in r.stdout.lower() for x in ('unknown identifier','unexpected token','unknown constant','invalid field','timeout','maximum recursion','unknown option'))
for i,(lo,hi) in enumerate(ranges):
    hits=[(n,m) for n,m in errors if lo<=int(n)<=hi]
    print(i,edits[i],hits[:1])
assert all(any(lo<=int(n)<=hi for n,m in errors) for lo,hi in ranges)
print('Lean NC PASS',len(edits))

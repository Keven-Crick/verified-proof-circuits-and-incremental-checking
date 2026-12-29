"""Independent accepted-request renderer. No access to the reference label file."""
from pathlib import Path
def dtt(xs,name):
    it=iter(xs);used=set()
    def atom(i):
        used.add(i)
        return f'P{i}'
    def ty():
        i=next(it)
        if i<16:return atom(i)
        if i==16:return f'({ty()} → {ty()})'
        if i==17:return 'Nat'
        if i<274:return f'(({(i-18)//16} : Nat) = {(i-18)%16})'
        if i<290:return f'((fun n : Nat => n) {i-274} = {i-274})'
        return {290:'Prop',291:'Type'}[i]
    def term(g):
        i=next(it)
        if i<256:return g[i]
        if i==256:
            a=f'a{len(g)}'
            return f'(fun {a} => {term([a]+g)})'
        if i==257:
            t=ty()
            return f'({term(g)} (show {t} from {term(g)}))'
        if i==258:return 'Prop'
        if i==259:
            j=next(it)
            return f'({atom(j//16)} → {atom(j%16)})'
        if i==260:return 'Nat'
        if i==261:return '(0 : Nat)'
        if i==262:return f'(Nat.succ {term(g)})'
        if i<279:return f'(Nat.rec (motive := fun n : Nat => n = n) {term(g)} (fun _ h => congrArg Nat.succ h) {i-263})'
        if i<295:return f'(Eq.refl ({i-279} : Nat))'
        if i<4391:
            x=i-295
            return f'(Eq.subst (motive := fun n : Nat => ({x%16} : Nat) = n) (show ({x//256} : Nat) = {x//16%16} from {term(g)}) {term(g)})'
        if i<4407:return f'(Nat.add_zero {i-4391})'
        return f'(show ({i-4407} : Nat) = {i-4407} from {term(g)})'
    target=ty();v=term([])
    assert next(it,None) is None
    kind='def' if target in ('Nat','Prop','Type') else 'theorem'
    variables='('+' '.join(f'P{k}' for k in sorted(used))+' : Prop)' if used else ''
    return f'{kind} {name} {variables} : {target} := {v}'
def lrat(xs,name):
    # Read the actual hints and emit proof terms for the generated chain class.
    it=iter(xs)
    def clause():return tuple(next(it) for _ in range(next(it)))
    cs={i:clause() for i in range(next(it))}
    def atom(x):return ('¬' if x%2==0 else '')+f'P{x//2}'
    variables=sorted({x//2 for c in cs.values() for x in c})
    header=f'theorem {name} ('+' '.join(f'P{k}' for k in variables)+' : Prop) '
    header+=' '.join(f'(h{i} : ' + ' ∨ '.join(map(atom,c))+')' for i,c in cs.items())+' : False := by'
    lines=[header]
    def derive(pivot,term,idx):
        x,y=cs[idx]
        assert x==pivot^1
        proof=f'(fun a => a {term})' if pivot%2 else term
        return y,f'(Or.resolve_left h{idx} {proof})'
    assert next(it)==1
    fresh=next(it);add=clause()
    idx,x=divmod(next(it),32)
    assert cs[idx]==(x,) and fresh not in cs
    y,v=derive(x,f'h{idx}',next(it)-131072)
    assert add==(y,)
    lines.append(f'  have h{fresh} : {atom(y)} := {v}')
    cs[fresh]=add
    assert next(it)==2
    del cs[next(it)]
    assert next(it)==0
    idx,x=divmod(next(it),32)
    assert cs[idx]==(x,)
    term=f'h{idx}'
    while True:
        h=next(it)
        if h>=131072:break
        idx,pivot=divmod(h,32)
        x,term=derive(x,term,idx)
        assert x==pivot
    z=h-131072
    assert cs[z]==(x^1,) and next(it,None) is None
    lines.append(f'  exact h{z} {term}' if x%2 else f'  exact {term} h{z}')
    return '\n'.join(lines)
if __name__=='__main__':
    files=[['import Init','set_option linter.unusedVariables false'] for _ in range(12)]
    counts=[0,0]
    for j,(line,yes) in enumerate(zip(Path('cases').read_text().splitlines(),Path('receipts/answers').read_bytes(),strict=True)):
        if not yes:continue
        gate,k,*xs=map(int,line.split())
        assert gate==248040
        files[sum(counts)%len(files)].append([dtt,lrat][k](xs,f'proof{j}'))
        counts[k]+=1
    for i,v in enumerate(files):Path(f'Proof{i}.lean').write_text('\n'.join(v)+'\n')
    Path('Batch.lean').write_text(''.join(f'import Proof{i}\n' for i in range(len(files))))
    print('Lean replay counts',counts,flush=True)

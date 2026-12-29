import json
from pathlib import Path
from artifacts import compose,search,primitive,indent
start="""import Init
set_option linter.unusedVariables false
def Even (m : Nat) : Prop := ∃ k : Nat, m = k+k
def stride (a b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => stride a b n + a
"""
def build(xs,certs,includeNeg=True):
    s=[start]
    for x in xs:
        name=x['id'];s.append('namespace '+name)
        def sym(p):return 't'+str(x['types'].index(p)+1)
        for p in x['types']:s.append('def '+sym(p)+' : Prop := '+p)
        for i,r in enumerate(x['rules']):
            ts=list(map(sym,r['pre']+[r['out']]))
            ty,term=primitive(r)
            s.append('theorem r'+str(i)+' : '+' → '.join(ts)+' := by\n  unfold '+' '.join(dict.fromkeys(ts))+'\n  exact ('+indent(indent(term))+'\n  )')
        target=sym(x['goal'])
        s.append('def target : Prop := '+target)
        if x['neg'] and includeNeg:s.append('theorem refuted : ¬ ('+x['goal']+') := '+x['neg'])
        for label,acts in certs.get(name,[]):
            s.append('theorem '+label+' : '+x['goal']+' := '+compose(x,acts))
        s.append('end '+name)
    return '\n'.join(s)+'\n'
if __name__=='__main__':
    c=json.loads(Path('tasks.json').read_text())
    Path('lean/Primitives.lean').write_text(build(c,{},False))
    Path('lean/Library.lean').write_text(build(c,{x['id']:[('referenceProof',search(x))] for x in c if not x['neg']}))

"""Offline only. Lean checks all types and every supplied primitive, even the unused alternatives."""
import json,textwrap
from pathlib import Path
def primitive(r):
    term=r['term']
    if r['pre']:
        ty=' → '.join('('+t+')' for t in r['pre']+[r['out']])
    else:ty=r['out']
    return ty,term
def indent(t):
    return '\n'+textwrap.indent(t,'  ')
def compose(x,actions):
    import re
    args=' '.join(re.findall(r'\((\w+(?: \w+)*) :',x['context']))
    left=iter(actions)
    def rec(t):
        a=next(left)
        r=x['rules'][a]
        assert r['out']==t
        return '('+' '.join(['r'+str(a),args]+[rec(p) for p in r['pre']])+')'
    out=rec(x['goal'])
    assert not list(left)
    return out
def build(cases,certs):
    s=['import Init','set_option linter.unusedSectionVars false','set_option linter.unusedVariables false']
    for x in cases:
        id=x['id']
        s.extend(['namespace '+id,'section'])
        if x['context']:
            s.append('variable '+x['context'])
            import re
            names=re.findall(r'\((\w+(?: \w+)*) :',x['context'])
            s.append('include '+' '.join(names))
        for a,r in enumerate(x['rules']):
            ty,term=primitive(r)
            s.append(f'theorem r{a} : {ty} :='+indent(term))
        if x['neg']:s.append("theorem refuted : ¬ ("+x['goal']+") := "+x['neg'])
        for name,actions in certs.get(id,[]):
            s.append('theorem '+name+' : '+x['goal']+' := '+compose(x,actions))
        s.extend(['end','end '+id])
    return '\n'.join(s)+'\n'
def search(x):
    def f(t):
        for a,r in enumerate(x['rules']):
            if r['out']==t:
                return [a]+sum([f(p) for p in r['pre']],[])
        raise ValueError
    return f(x['goal'])
if __name__=='__main__':
    xs=json.loads(Path('tasks.json').read_text())
    Path('lean/Library.lean').write_text(build(xs,{x['id']:[('referenceProof',search(x))] for x in xs if not x['neg']}))

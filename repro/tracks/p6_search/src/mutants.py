"""Actual Lean errors required on each deliberately invalid derivation. No hash-only tests."""
import re,subprocess,json,sys
from pathlib import Path
from defs import build
from artifacts import search
def run():
    xs=json.loads(Path('tasks.json').read_text())
    s=build(xs,{x['id']:[('referenceProof',search(x))] for x in xs if x['neg'] is None})
    assert s==Path('lean/Library.lean').read_text()
    def compile(text):
        src=Path('lean/MutationBatch.lean')
        if src.exists():raise FileExistsError(src)
        src.write_text(text)
        try:
            res=subprocess.run(['lean','-DElab.async=false',src.name],cwd='lean',capture_output=True,text=True,timeout=180)
            return res.returncode,res.stdout+res.stderr
        finally:src.unlink()
    status,msg=compile(s)
    if status or msg.strip():raise RuntimeError('positive control failed '+msg[:500])
    work=[];lines=[];meta={}
    for x in xs:
        name=x['id']
        ctx=' '.join(re.findall(r'\((\w+(?: \w+)*) :',x['context']))
        bad=next(i for i,r in enumerate(x['rules']) if r['out']!=x['goal'] and not r['pre'])
        offending=f'r{bad} {ctx}'
        # On binary proofs omit the closing argument instead. On refuted statements
        # attempt the constructor without its False premise.
        reason='wrong consequent'
        if x['neg']:
            b=next(i for i,r in enumerate(x['rules']) if r['out']==x['goal'])
            offending=f'r{b}';reason='smuggled open premise'
        elif len(search(x))==3:
            b,c,d=search(x)
            offending=f'r{b} {ctx} (r{c} {ctx})';reason='deleted final step'
        meta[name]=(offending,reason,x['goal'])
    for line in s.splitlines():
        if line.startswith('namespace '):name=line.split()[1]
        if line.startswith('theorem referenceProof ') or line.startswith('theorem refuted '):
            bad,reason,goal=meta[name]
            line='theorem broken : '+goal+' := '+bad.rstrip()
            work.append(dict(id=name,kind=reason,line=len(lines)+1,source=line))
        lines.append(line)
    assert len(work)==88
    txt='\n'.join(lines)+'\n'
    status,log=compile(txt)
    errors=re.findall(r'MutationBatch\.lean:(\d+):\d+: error: ([^\n]+)',log)
    if status!=1 or len(errors)!=88 or sorted(int(n) for n,_ in errors)!=[x['line'] for x in work]:
        print(log[:1600]);raise RuntimeError(('wrong error set',status,len(errors),[x['id'] for x in work if x['line'] not in {int(n) for n,_ in errors}]))
    for (_,msg),case in zip(sorted(errors,key=lambda e:int(e[0])),work):
        if 'type mismatch' not in msg.lower():raise RuntimeError(msg)
        case['error']=msg
    data=json.dumps(work,ensure_ascii=False,indent=1)+'\n'
    for name,content in [('audit/lean_negative.json',data),('audit/mutants.log',log)]:
        if sys.argv[1:]==['--emit']:Path(name).write_text(content)
        elif Path(name).read_text()!=content:raise ValueError(name)
    print('Lean rejected',len(work),'of',len(xs),'individually located mutants')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()

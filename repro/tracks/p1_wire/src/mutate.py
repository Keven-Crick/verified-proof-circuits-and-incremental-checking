"""Compile clean laws then 48 distinct single-line corruptions separately."""
import json,re,sys,subprocess,pathlib,concurrent.futures,os
P=pathlib.Path
def audit(out):
    root=P(out)
    original=P('lean/Laws.lean').read_text().splitlines()
    entries=json.loads(P('src/mutations.json').read_text())
    lines=set()
    for key,(j,p,w) in entries.items():
        if j in lines or p==w or not original[j-1].startswith('theorem '+key+' ') or not original[j-1].endswith(' := '+p):
            raise ValueError((key,j))
        lines.add(j)
    if len(lines)!=40:raise ValueError(lines)
    rup=P('lean/Rup.lean').read_text().splitlines()
    for key,p,w in [
        ('filter','exact ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true hn⟩,e⟩','exact ⟨l,hl,e⟩'),
        ('force','exact ht ⟨b,h,eb⟩','exact ht ⟨b,h,ea⟩'),
        ('conflict','exact noEmpty hc','exact noEmpty ht'),
        ('propagate','exact ih ok (force hc ht)','exact ih ok ht'),
        ('delete','exact deleted live i','exact live'),
        ('learn','exact rupSound live h','exact live y hy'),
        ('advance','exact stepSound live (by assumption)','exact live'),
        ('refutation','· exact runSound (startLive hv) ok','· exact runSound hv ok')]:
        hits=[j for j,l in enumerate(rup,1) if l.endswith(p)]
        j,=hits
        entries['rup_'+key]=(j,p,w)
    def run(item):
        key,(j,p,w)=item
        mut=(rup if key.startswith("rup_") else original)[:]
        mut[j-1]=mut[j-1][:-len(p)]+w
        name='Bad_'+key+'.lean'
        (root/name).write_text('\n'.join(mut)+'\n')
        proc=subprocess.run(['lean','-DElab.async=false','-DwarningAsError=false',name],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180,env={**os.environ,'LEAN_NUM_THREADS':'1'})
        s=proc.stdout
        (root/(key+'.log')).write_text(s)
        errors=re.findall(re.escape(name)+r':(\d+):(\d+): error(?:\\(lean\\.\\w+\\))?: ([^\n]*)',s)
        if proc.returncode!=1 or not errors or {int(r[0]) for r in errors}!={j} or re.search('heartbeat|timeout|out of memory|unknown identifier|unexpected token|unknown module',s,re.I):
            raise ValueError((key,j,errors,s[:400]))
        return dict(name=key,line=j,column=int(errors[0][1]),exit=proc.returncode,reason=errors[0][2])
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        print(json.dumps(list(pool.map(run,entries.items())),indent=2))
if __name__=='__main__':audit(sys.argv[1])

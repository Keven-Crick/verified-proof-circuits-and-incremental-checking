from pathlib import Path
import concurrent.futures,json,re,subprocess
jobs=[]
def add(m,old,new,th):
    s=Path(m+'.lean').read_text()
    assert s.count(old)==1,(old,s.count(old))
    start=next(i for i,l in enumerate(s.splitlines(),1) if 'theorem '+th+' ' in l)
    stop=next((i for i,l in enumerate(s.splitlines(),1) if i>start and l and not l.startswith((' ','|'))),len(s.splitlines())+1)
    jobs.append((len(jobs),m,old,new,th,start,stop,s[:s.index(old)].count('\n')+1,s.replace(old,new)))
for a,b in [('same i j) yes','same i i) yes'),('eqT a c) (eqT b d','eqT a a) (eqT b d'),('eqT a c) (eqT b d','eqT a c) (eqT b b'),('same i k) (same j l','same i i) (same j l'),('same i k) (same j l','same i k) (same j j'),('.beta j => same i j','.beta j => same j j'),('_,_ => .gate .fail','_,_ => .gate .pass')]:
    add('DTT',a,b,'tyS')
for a,b in [('none => no','none => yes'),('.variable (eqT u t)','.variable (eqT t t)'),('check (a::g) p b','check (b::g) p b'),('.lam _,_ => no','.lam _,_ => yes'),('p (.arr a t)','p (.arr t a)'),('check g q a','check g q t'),('.sort (eqT .univ t)','.sort (eqT .prop t)'),('.pi (eqT .prop t)','.pi (eqT .nat t)'),('.natT (eqT .univ t)','.natT (eqT .prop t)'),('.zero (eqT .nat t)','.zero (eqT .prop t)'),('check g p .nat','check g p .prop'),('check g p (.eqn 0 0)','check g p (.eqn i i)'),('.refl (eqT (.eqn i i)','.refl (eqT (.eqn i 0)'),('check g e (.eqn i j)','check g e (.eqn i i)'),('check g p (.eqn k i)','check g p (.eqn k k)'),('eqT (.eqn k j) t','eqT (.eqn j k) t'),('.constN (eqT (.eqn i i)','.constN (eqT (.eqn 0 i)'),('eqT (.beta i) t','eqT (.eqn i i) t')]:
    add('DTT',a,b,'sound')
for a,b,th in [('(x.1,!x.2)','(x.1,x.2)','propagate'),('same x.1 y.1','same x.1 x.1','eqLS'),('(.raw y.2)','(.raw x.2)','eqLS'),('[] => no','[] => yes','hitS'),('.anyHint (eqL x y)','.both (eqL x y)','hitS'),('[] => yes','[] => no','subS'),('.allHint (hit x a)','.either (hit x a)','subS'),('.clash (sub a c)','.clash (sub c a)','propagate'),('.unit (both (hit x c)','.either (both (hit x c)','propagate'),('sub (x::a) c)) (rup','sub (x::a) a)) (rup','propagate'),('rup d (flip x::a) h)','rup d (x::a) h)','propagate'),('.finish (rup d [] h)','.either (rup d [] h)','noModel'),('.add (rup d a h)','.either (rup d a h)','noModel'),('.del yes (check','.either yes (check','noModel'),('if j=i then x','if j=i then some []','noModel')]:
    add('LRAT',a,b,th)
for a,b,th in [('.malformed => no','.malformed => yes','refSound'),('id = 248040 then','id = 248041 then','clean'),('else none)','else some true)','clean'),('some (checker r)','some true','antiSpoof')]:
    add('Latch',a,b,th)
def test(z):
    i,m,a,b,th,lo,hi,line,s=z
    f=f'Bad{i}.lean'
    Path(f).write_text(s)
    r=subprocess.run(['lean','-DElab.async=false','-j1',f],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=300)
    err=re.search(r'^Bad\d+\.lean:(\d+):\d+: error.*',r.stdout,re.M)
    if r.returncode!=1 or not err or not lo<=int(err[1])<hi or re.search('unexpected token|unknown identifier|invalid syntax',r.stdout,re.I):
        print('escape',i,th,lo,hi,r.stdout[:270],flush=True)
        return None
    return dict(module=m,line=line,old=a,new=b,target=th,error=err[0])
with concurrent.futures.ThreadPoolExecutor(4) as pool:data=list(pool.map(test,jobs))
assert all(data) and len(data)>=35
Path('../receipts/mutants.json').write_text(json.dumps(data,indent=1)+'\n')
print(len(data),'localized Lean rejections')

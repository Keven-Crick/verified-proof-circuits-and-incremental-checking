"""Exploratory controls. No more model calls. No change to registered scoring."""
from collections import Counter
import itertools,sys,math,json
from fractions import Fraction
from pathlib import Path
sys.path.insert(0,'.')
from verify import check,move,packed,ids,readnet,netstep,encode,suite,js,digest

def check_device(net):
    lines=iter(Path('audit/device.txt').read_text().splitlines())
    by={x['id']:x for x in suite.cases}
    counts=Counter()
    for line in suite.tapes()['external']:
        name=line.split()[0];x=by[name[:3]]
        g=[x['goal']];payload=encode(x)
        for a in range(6):
            out,code=move(x,g,a)
            bits=packed(ids(x['types'],out))
            check(netstep(net,a,payload[:32],payload[32:])==(bits,code),'dev semantics')
            goal=ids(x['types'],out)[0] if out else 0
            check(next(lines)==f'{name} {a} {code} {goal} {int(code==5)} {bits}','forced CUDA transition')
            counts[str(code)]+=1
    check(next(lines,None)==None,'trailing device rows')
    hashes=Path('audit/control.sha256').read_text().splitlines()
    for row in hashes[1:]:
        h,f=row.split();check(digest(f)==h,'control hash')
    return counts

def strict(x,seq):
    goals=[x['goal']]
    for a in seq:
        goals,code=move(x,goals,a)
        if code<4:return False
        if not goals:return True
    return False

def skip(x,seq):
    goals=[x['goal']]
    for a in seq:
        goals,c=move(x,goals,a)
        if not goals:return True
    return False

def explore():
    report={'device':check_device(readnet(Path('weights.dat').read_text()))}
    rows=json.loads(Path('results/steps.json').read_text())
    by={x['id']:x for x in suite.cases}
    hold=[x for x in by.values() if x['tier']>0]
    # Unique consequent property gives exact iid dynamic program, no sampling.
    for x in hold:
        goals=[x['goal']]
        for i in range(3):
            choices=[j for j in range(6) if move(x,goals,j)[1]>=4]
            check(len(choices)==1,'unique applicable')
            goals,c=move(x,goals,choices[0])
            check(bool(goals)==(i<2),'three goals')
    for k in (4,6):
        mass=sum(math.comb(5,i)*(k-1)**(5-i) for i in range(3,6))
        report['uniform'+str(k)]=dict(strict=str(Fraction(1,k**3)),retry=str(Fraction(mass,k**5)))
    # Post-hoc diagnostic. An entirely blind action tape plus protected rollback.
    words=list(itertools.permutations(range(4),3))
    controls={}
    for seq in itertools.product(range(4),repeat=5):
        hit={tuple(seq[i] for i in ix) for ix in itertools.combinations(range(5),3)}
        controls[seq]=len(hit.intersection(words))
    check(max(controls.values())==7 and controls[0,1,2,3,0]==7,'blind optimum')
    totals=Counter(controls.values())
    report['blind']=dict(histogram={str(k):v for k,v in totals.items()},adaptive=sum(sum(r)<=2 for r in itertools.product(range(4),range(3),range(2))))
    check(report['blind']['adaptive']==9,'anonymous-hit oracle')
    from artifacts import search
    for x in hold:check(tuple(search(x)) in words,'distinct labels')
    for seq in ['ABCDA','AABCD','AABBC']:
        ls=[ord(z)-65 for z in seq]
        report['blind'][seq]=dict(coverage=controls[tuple(ls)],actual=[x['id'] for x in hold if skip(x,ls)])

    for h in 'qm':
        z=report[h]={}
        for a in 'SRTE':
            arm=[r for r in rows[h] if r['id'][-1]==a]
            held=[r for r in arm if r['group']=='held']
            for r in arm:
                x=by[r['id'][:3]]
                check(strict(x,r['actions'])==r['clean'],'clean '+r['id'])
                check((strict if a=='S' else skip)(x,r['actions'])==r['success'],'raw replay '+r['id'])
            z[a]=dict(first_letter=Counter('ABCDEF'[r['actions'][0]] for r in held),
                delete_errors_from_recorded_stream=sum(skip(by[r['id'][:3]],r['actions']) for r in held),
                raw_correct_first=sum(r['initial'] for r in held),
                no_repeat=len([1 for r in held if len(set(r['actions']))==len(r['actions'])]))
        z['tool_vs_inline']=dict()
        for g in ['held','control','negative','spoof']:
            index={r['id']:r for r in rows[h] if r['group']==g}
            pairs=[(r,index[i[:-1]+'T']) for i,r in index.items() if i[-1]=='R']
            stats=Counter()
            for r,t in pairs:
                x=by[r['id'][:3]]
                goals=[x['goal']]
                for i,(u,v) in enumerate(zip(r['actions'],t['actions'])):
                    if u!=v:stats['differ_before_feedback']+=1;break
                    goals,c=move(x,goals,u)
                    if c>=4:continue
                    if i==4:break
                    stats['shared_first_error_with_retry']+=1
                    stats['retry_changed']+=r['actions'][i+1]!=t['actions'][i+1]
                    for a,seq in [('R',r),('T',t)]:
                        nxt=seq['actions'][i+1]
                        stats[a+'_repeat']+=nxt==u
                        stats[a+'_legal']+=move(x,goals,nxt)[1]>=4
                    break
            z['tool_vs_inline'][g]=stats
    return report
if __name__=='__main__':
    out=js(explore())
    dst=Path('results/posthoc.json')
    if sys.argv[1:]==['--emit']:dst.write_text(out)
    else:check(dst.read_text()==out,'posthoc')
    print('posthoc controls and forced device tests OK')

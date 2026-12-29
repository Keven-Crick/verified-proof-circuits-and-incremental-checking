"""Validate the local run chronology. Local records are not third-party attestation."""
from pathlib import Path
import datetime as dt,json,sys
sys.path.insert(0,'.')
from verify import check,digest,js
def utc(s):return dt.datetime.strptime(s,'%Y-%m-%dT%H:%M:%SZ')
def event(s,k):return utc(next(x for x in s if x.startswith(k+' ')).split()[1])
freeze=Path('audit/freeze').read_text().splitlines()
start=dt.datetime.strptime(freeze[0],'%a %b %d %H:%M:%S UTC %Y')
commit=Path('audit/recovery').read_text().splitlines()
for line in commit[1:]:
    h,p=line.split()
    check(digest(p)==h,'continuation')
jobs=[]
for f in sorted(Path('results').glob('*.log')):
    lines=f.read_text().splitlines()
    queue=event(lines,'queued')
    begin=event(lines,'admitted')
    end=event(lines,'finished')
    guard=next(x for x in lines if x.startswith('admitted ')).split()
    memory=int(guard[-1].split('=')[1])
    check(start<=queue<=begin<=end<utc('2026-12-29T05:25:00Z'),'order')
    check(guard[2]==freeze[1] and guard[4]==str(f.with_suffix('.in')),'host/input')
    check(memory>(53500000 if f.stem[0]=='q' else 30500000),'available memory')
    check((end-begin).total_seconds()<120,'bound')
    check('live: OK' in lines and lines[-1].startswith('finished '),'runner ok')
    jobs.append(dict(begin=begin.isoformat(),end=end.isoformat(),queued=queue.isoformat(),id=f.stem,
                     elapsed_s=int((end-begin).total_seconds()),available_KiB=memory,
                     input_sha256=digest(f.with_suffix('.in')),raw_sha256=digest(f.with_suffix('.raw'))))
jobs.sort(key=lambda x:x['begin'])
for a,b in zip(jobs,jobs[1:]):check(a['end']<=b['begin'],'overlap')
for h in 'qm':
    check(Path('audit/continuation.'+h).read_text().strip().endswith('COMPLETE'),'driver')
    check(max(j['end'] for j in jobs if j['id'].startswith(h+'i'))<=min(j['begin'] for j in jobs if j['id'].startswith(h+'e')),'internal first')
summary=json.loads(Path('results/summary.json').read_text())
steps=json.loads(Path('results/steps.json').read_text())
comparisons={}
for h in 'qm':
    for p in summary[h]['prose']:
        check(p['same'] and p['mismatches']==0,'prose retention')
    for a in 'RT':
        check(summary[h]['first'][a]['first_differing_words']==0,'first row retention')
    allr={r['id']:r for r in steps[h]}
    pairs={}
    for g in ['all','held','control','negative','spoof']:
        rows=[(v,allr[k[:-1]+'E']) for k,v in allr.items() if k[-1]=='T' and (g=='all' or g==v['group'])]
        eq=[(t,e) for t,e in rows if t['actions']==e['actions']]
        pairs[g]=dict(total=len(rows),equal_trajectories=len(eq),
            external_faster_all=sum(e['wall_ns']<t['wall_ns'] for t,e in rows),
            external_faster_equal=sum(e['wall_ns']<t['wall_ns'] for t,e in eq),
            external_minus_T_equal_ns=sum(e['wall_ns']-t['wall_ns'] for t,e in eq),
            external_minus_T_equal_mJ=sum(e['mJ']-t['mJ'] for t,e in eq))
    comparisons[h]=pairs
result=js(dict(batches=jobs,external_vs_T=comparisons))
out=Path('audit/timeline.json')
if sys.argv[1:]==['--emit']:out.write_text(result)
else:check(out.read_text()==result,'clock proof')
print('verification of job chronology and exact parity passed',len(jobs),'shards')

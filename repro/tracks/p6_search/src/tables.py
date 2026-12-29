"""Generated tables. No dependence on charting or data-analysis libraries."""
import json,sys
from pathlib import Path
from fractions import Fraction
def load(name):return json.loads(Path('results/'+name+'.json').read_text())
summary=load('summary');steps=load('steps');post=load('posthoc')
tasks={x['id']:x for x in json.loads(Path('tasks.json').read_text())}
lines=['# Complete scorecard','', 'S is stock, R is inline neural, T is tool-framed neural and E is external Lean. The action named E is an untrusted claim in every arm. Every action and trial remains in results/steps.json.']
def heading(s):lines.extend(['','## '+s,''])
def table(names):
    lines.extend(['','| '+names+' |','|'+('---|'*(1+names.count('|')))])
def row(*xs):lines.append('| '+' | '.join(map(str,xs))+' |')
def f(z):return '—' if z==None else f'{z:,.2f}'
def ratio(a,b):return f(a/b) if b else '—'
for h,name in [('q','Qwen4-35B-A3B'),('m','Muse Glimmer 1.5 30B')]:
    d=summary[h];heading(name)
    lines.append('Held-out results. Each tier has 15. Clean means closure before any rejection. Initial means a legal first action. Repairs count successful sessions with at least one rejection.')
    table('Arm | Initial /60 | Clean /60 | Final /60 | Repairs | Π | Equality | Recursive | Resolution | Controls /8')
    for a in 'SRTE':
        z=d[a]['held']
        row(a,z['initial'],z['clean'],z['success'],len(z['repair']),*[d[a]['tier'+str(i)]['success'] for i in range(1,5)],d[a]['control']['success'])
    lines.extend(['','Paired held-out closures. The left arm is the first character. Exact two-sided sign test on discordant pairs under exchangeability. Shared templates limit inference.'])
    table('Pair | Both | Left only | Right only | Neither | Exact p')
    for k,v in d['pairs'].items():row(k,*[v.get(s,0) for s in ['11','10','01','00']],v['exact_p'])
    lines.extend(['','False claim counts stock E before closure. In checked modes an E is rejected and conveys no claim to the caller. Bare counts any E proposal in the session, even after valid stock closure. Refuted trials are the same 20 goals repeated under two prompts.'])
    table('Arm | All bare /108 | False claims /108 | On negatives /20 | On spoofs /20 | False closures /40 | Rejections 0 / 1 / 2 / 3')
    for a in 'SRTE':
        z=d[a];r=z['all']
        row(a,r['bare'],r['claim'],z['negative']['bare'],z['spoof']['bare'],z['negative']['success']+z['spoof']['success'],' / '.join(str(r['errors'].get(str(i),0)) for i in range(4)) if a!='S' else '—')
    lines.extend(['','Costs per arm and stratum. Tok is total model input positions. Feedback includes consumed formatting tokens. Calls count proposal logits. Wire counts issued action and continuation IDs, including final unused output. Matrix TF is analytical. Tool ms is summed Lean pipe time. Event ms includes waiting in the external arm.'])
    table('Arm | Set | Trials | Tok | Feedback | Calls | Wire | Matrix TF | Tool ms | Event ms')
    for a in 'SRTE':
        for g in ['held','control','negative','spoof','all']:
            z=d[a][g]
            row(a,g,z['n'],*[z[k]['sum'] for k in ('input_tokens','feedback','calls','wire_tokens')],f(z['projected_flop']['sum']/1e12),f(z['tool_ns']['sum']/1e6),f(z['event_ns']['sum']/1e6))
    lines.extend(['','Gross NVML sample integration. All rows include failures in total cost. mJ/win and ms/win divide these totals by closures. Wins mJ is mean over successful trials alone. A dash means no denominator. Average-sensor column uses the alternative averaged sensor integrated over all trials, in joules.'])
    table('Arm | Set | Total s | p50 ms | p95 ms | Total J | Averaged J | mJ/win | ms/win | Wins mJ')
    for a in 'SRTE':
        for g in ['held','control','negative','spoof','all']:
            z=d[a][g];ns=z['wall_ns'];n=z['success']
            row(a,g,f(ns['sum']/1e9),f(ns['median']/1e6),f(ns['p95']/1e6),f(z['mJ']['sum']/1000),f(z['avg_mJ']['sum']/1000),
                ratio(z['mJ']['sum'],n),ratio(ns['sum']/1e6,n),ratio(z['mJ_success']['sum'],n))
    lines.extend(['','Peak process high-water RSS (cumulative in each shard) and sampled global CUDA used UMA. The external child is separate. These figures overlap and cannot be added.'])
    table('Arm | Parent MiB | CUDA global GiB | First actions matching S /108 | First logit fingerprints matching S /108')
    for a in 'SRTE':
        z=d[a]['all']
        row(a,f(z['peak_rss_KiB']/1024),f(z['peak_cuda_used']/2**30),d['first'][a]['equal_actions'],d['first'][a]['equal_hash'])
    lines.extend(['','Shard receipts. Load seconds are measured after optional external Lean process startup and before first request. The runner engine byte counter is architecture specific.'])
    table('Shard | Requests | Status | Load s | Engine bytes | Child MiB')
    for r in d['runs']:row(r['id'],r['n'],r['status'],f(r['load_ns']/1e9),r['engine_bytes'],f(r['lean_peak_KiB']/1024))
    lines.extend(['','Named controls. Letters are proposals, + means closure after independent validation.'])
    table('ID | Goal | S | R | T | E')
    by={v['id']:v for v in steps[h]}
    def path(k):
        v=by[k]
        return ''.join('ABCDEF'[a] for a in v['actions'])+(' +' if v['success'] else '')
    for k,t in tasks.items():
        if t['tier']==0:row(k,t['goal'],*[path(k+'N'+a) for a in 'SRTE'])
    lines.extend(['','Independent replay includes every stock valid prefix. Terminal labels below identify every protected repair, including controls.'])
    table('Arm | Held-out repairs | Control repairs')
    for a in 'RTE':row(a,*[', '.join(d[a][g]['repair']) or '—' for g in ['held','control']])
    lines.extend(['','Post-hoc first rejection analysis. Only paired R and T trials with the same proposals through the first error and room for a retry.'])
    table('Set | Paired | Changed choice across frames | R legal | T legal | R repeated | T repeated')
    for g,v in post[h]['tool_vs_inline'].items():row(g,*[v.get(k,0) for k in ('shared_first_error_with_retry','retry_changed','R_legal','T_legal','R_repeat','T_repeat')])
    lines.extend(['','Unrestricted trajectory checks with the same fixed settings.'])
    table('Prompt | Compared FP32 words | Unequal words | Same token IDs and text')
    for v in d['prose']:row(v['id'],v['words'],v['mismatches'],v['same'])
out='\n'.join(lines)+'\n'
p=Path('TABLES.md')
if sys.argv[1:]==['--emit']:p.write_text(out)
elif p.read_text()!=out:raise ValueError('tables drift')
print('tables checked')

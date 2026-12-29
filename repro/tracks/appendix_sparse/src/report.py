"""Render quantitative annex from audited aggregates. No request-level extrapolation."""
import json
from pathlib import Path as P
def tabs(d):
    t=[]
    def add(s=''):t.append(s)
    def line(v):add('|'+'|'.join(str(x) for x in v)+'|')
    def head(v):
        line(v);line(['---']+['---:']*(len(v)-1))
    def show(x):return f'{x:,.3f}' if x<1000 else f'{x:,.0f}'
    def rows(k):
        for name in ('identity','illtyped','composition','higher','rup'):
            for b in (1,8,32,128,512):
                key=name+'.'+str(b)
                if key in d[k]:yield name,b,d[k][key]
    add('# Measured trial tables')
    add()
    add('Each time is a median over three cycles. µs/proof is amortized over candidates. Batch latency is the same value multiplied by B. Rates are computed from unrounded totals. A higher time ratio means that the numerator took longer.')
    for k,title,methods in [('host','Single-core campaign',['cpu','lut','rv']),('fast','Complete sparse sweeps',['cuda','fold','cpu','lut','rv']),('paired','Causal eager-layer pairs',['dense','cuda','fold','cpu','lut','rv'])]:
        if not d[k]:continue
        add();add('## '+title);add()
        add('Elapsed µs per proof');add()
        head(['Family','B','N','Hints']+methods)
        for name,b,r in rows(k):
            line([name,b,r['n'],r['hints']]+[show(r[a+'_us']) for a in methods])
        add();add('Proofs per second');add()
        head(['Family','B']+methods)
        for name,b,r in rows(k):
            line([name,b]+[show(r[a+'_pps']) for a in methods])
        add();add('RUP hints per second');add()
        head(['Family','B','Hints']+methods)
        for name,b,r in rows(k):
            if name=='rup':line([name,b,r['hints']]+[show(r[a+'_hps']) for a in methods])
        g=[a for a in methods if a in ('cuda','fold','dense')]
        if g:
            add();add('Integrated GPU nJ per proof and, for RUP only, nJ per hint');add()
            head(['Family','B']+[m+' proof' for m in g]+[m+' hint' for m in g])
            for name,b,r in rows(k):
                line([name,b]+[show(r[m+'J_nJ_proof']) for m in g]+[show(r[m+'J_nJ_hint']) if name=='rup' else '—' for m in g])
        if k=='paired':
            add();add('Median paired time ratios and mean batch latency in µs at the median cycle');add()
            head(['Family','B','dense / cuda','dense / fold','cuda / cpu','fold / lut','dense batch','cuda batch','fold batch'])
            for name,b,r in rows(k):
                line([name,b]+[show(r[m]) for m in ('dense_over_cuda','dense_over_fold','cuda_over_cpu','fold_over_lut')]+[show(b*r[m+'_us']) for m in g])
    if d.get('register'):
        add();add('## Supplemental register-stack experiment');add()
        head(['Family','B','GPU fold µs','GPU stack µs','C++ lut µs','fold / stack','lut / stack','stack proofs/s','stack hints/s','stack nJ/proof','stack nJ/hint'])
        for name,b,r in rows('register'):
            line([name,b]+[show(r[m]) if m in r else '—' for m in ('fold_us','stack_us','lut_us','fold_over_stack','lut_over_stack','stack_pps','stack_hps','stackJ_nJ_proof','stackJ_nJ_hint')])
    add()
    add('cpu = C++ indexed, lut = C++ folded, rv = emulated RV32IM, cuda = CUDA indexed, fold = CUDA folded, stack = CUDA warp ballot and register stack, dense = the audited PyTorch BF16 layer. The singletons repeat the same proof B times. N counts measured candidate presentations in one cycle. The causal comparison uses the exact subset shown in that section for every method.')
    add();add('## Projection accounting');add()
    add('Totals over input records, before any batch replication. Column d counts gates whose down row has d stored entries per selected expert. Active MAC counts only nonzero products. Direct and folded refer to steady-state floating-point arithmetic after numerical enrollment.')
    add()
    head(['Family','Gates','d=0','d=1','d=2','d=3','d=4','True gates','Dense MAC','Sparse MAC','Active MAC','Direct FLOP','Folded FLOP'])
    for name in ('identity','illtyped','composition','higher','rup','corpus'):
        r=d['arithmetic'][name]
        line([name]+[f'{x:,}' for x in [r['gates'],*r['hist'],r['ones'],r['denseMAC'],r['selectedSparseMAC'],r['arithmeticNonzeroMAC'],r['directFLOP'],r['foldedFLOP']]])
    add();add('## Sensor cross-check');add()
    add('Whole sensor windows include all interleaved methods and gaps. The two NVML signals have different update intervals and filtering. The last column reports the peak allocation tracked by PyTorch where collected. Do not attribute the cumulative reading to individual methods.')
    add()
    head(['Shard','Samples','Window s','Median spacing ms','Max spacing ms','Power integral J','Counter delta J','PyTorch bytes'])
    for name,r in sorted(d['sensors'].items()):
        line([name,r['samples']]+[f'{r[m]:.3f}' if r[m] is not None else '—' for m in ('elapsed_s','median_ms','max_ms','integral_J','counter_J')]+[r['peak'] or '—'])
    return '\n'.join(t)+'\n'
if __name__=='__main__':P('TABLES.md').write_text(tabs(json.loads(P('results/summary.json').read_text())))

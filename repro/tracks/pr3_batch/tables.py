import json,statistics,sys
from pathlib import Path
def matrices(model):
    rows=[l.split() for l in Path('results/'+model+'.shape').read_text().splitlines()]
    # Scope is the named linear maps, excluding indexing, stream mixing, recurrence and output head.
    mats=[r for r in rows if r[0].startswith('blk.') and not any(x in r[0] for x in ['.hc_', '.indexer.', 'conv1d']) and len(r)==3 and int(r[2])>0]
    assert len(mats)==(52*5 if model=='m' else 30*10+10*9+2),len(mats)
    return sum(int(a)*int(b) for _,a,b in mats)+(40*8*3*2048*512 if model=='q' else 0)
def table():
    import verify as v
    D=json.loads(Path('results/metrics.json').read_text())
    lines=['# Recorded GB10 paired results','']
    for model in 'qm':
        def emit(x):lines.append(x)
        tr=D[model]['trials']
        emit('## '+('Qwen4' if model=='q' else 'Muse Glimmer'))
        emit('')
        emit('Probe triples (gate, vocabulary, unequal words) '+str(D[model]['probes']))
        emit('')
        count=matrices(model)
        emit(f'Matrix subset per input token {count:,} MACs. Power integration is per call. Meter values are trial counter deltas. RSS is KiB and sampled device use is GiB.')
        emit('')
        emit('|Arm|Solved /5|Refuted closed /3|Calls|Feedback|Input|Wall s|Continuation s|NVML J|Power integral J|RSS|UMA|Nominal TF|Subset TF|')
        emit('|'+'---|'*14)
        summary=[]
        use=all(t['meter']!=None for t in tr)
        for i,n in enumerate(v.names):
            ts=[t for t in tr if t['arm']==i]
            S=lambda f:sum(t[f] for t in ts)
            solved=S('solved');calls=S('calls');wall=S('wall')/1e9;cont=S('cont')/1e9
            fb=S('feedback');tok=S('tokens');energy=S('meter' if use else 'estimate')
            met=f'{energy:.3f}' if use else 'NA'
            ref=sum(t['solved'] for t in ts if v.tasks[t['id'][:3]]['neg'])
            rss=max(t['rss'] for t in ts);uma=max(t['uma'] for t in ts)/2**30
            emit(f"|{n}|{solved}|{ref}|{calls}|{fb}|{tok}|{wall:.5f}|{cont:.5f}|{met}|{S('estimate'):.3f}|{rss}|{uma:.2f}|{tok*(.006 if model=='q' else .060):.3f}|{2*tok*count/1e12:.3f}|")
            summary.append((fb,cont,wall,energy,solved,ts))
        emit('')
        emit('|Arm|Feedback ratio|Continuation ratio|Wall ratio|Energy ratio|s/solve|J/solve|Weighted median/max µs|Head median/max µs|Masked|')
        emit('|'+'---|'*10)
        for i,(fb,cont,wall,en,solved,ts) in enumerate(summary):
            def times(f):
                y=sum((t[f] for t in ts),[])
                return f'{statistics.median(y)/1000:.2f}/{max(y)/1000:.2f}'
            ratios='|'.join(f'{b/z:.2f}' if z else 'zero cost' for b,z in zip(summary[0],[fb,cont,wall,en]))
            norm=f'{wall/solved:.4f}|{en/solved:.3f}' if solved else 'NA|NA'
            emit(f"|{v.names[i]}|{ratios}|{norm}|{times('weighted')}|{times('head')}|{sum(t['masked'] for t in ts)}|")
        emit('')
        emit('Per-trial trajectories, A–H for commits and lower case for rejections. A stalled tile shows the highest rejected action. A star marks a checked closure.')
        emit('')
        emit('|Task|'+'|'.join(v.names)+'|')
        emit('|'+'---|'*10)
        for id in v.cases:
            trajectory=lambda t:''.join(chr((65 if c>=4 else 97)+a) for a,c in t['steps'])+('*' if t['solved'] else '')
            emit('|'+id+'|'+'|'.join(trajectory(next(t for t in ts if t['id']==id)) for *_,ts in summary)+'|')
        emit('')
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    p=Path('TABLES.md')
    if sys.argv[1:]==['--generate']:p.write_text(table())
    else:assert p.read_text()==table()

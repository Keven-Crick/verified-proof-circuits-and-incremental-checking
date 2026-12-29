"""Derive the compact report numbers from rechecked evidence."""
from bank import get
def render(d):
    live=d['live'];timings=d['timings']
    out=[]
    def put(s):out.append(s)
    put('## Measured live paths')
    put('')
    put('|Session|Calls|Ports used|Proof state B|Host peak KiB|Wall s|GB10 J|Forward median ms|Check median µs|Sum of checks ms|FFN TF est.|')
    put('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for tag,v in sorted(live.items(),key=lambda z:(z[1]['model'],z[1]['L'])):
        put('|%s|%d|%d|%d|%d|%.4f|%.3f|%.3f|%.2f|%.3f|%.3f|'%(tag,v['calls'],v['distinctPorts'],v['lane'],v['peakKiB'],v['ns']/1e9,v['energy'],v['medianT']/1e6,v['medianA']/1e3,v['proofNs']/1e6,v['ffnEstimate']/1e12))
    put('')
    put('## Matched trajectory replays')
    put('')
    put('All times in microseconds per complete trajectory. GPU energy in millijoules per trajectory. I and F mean incremental and full. Ratios are medians of paired F/I values.')
    put('')
    put('|Session|CUDA I|CUDA F|Time ×|GB10 I|GB10 F|Energy ×|RV32 I|RV32 F|Time ×|')
    put('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for tag,v in sorted(live.items(),key=lambda z:(z[1]['model'],z[1]['L'])):
        q=timings[tag]
        put('|%s|%.2f|%.2f|%.2f|%.4f|%.4f|%.2f|%.2f|%.2f|%.2f|'%(tag,*(x/1e3 for x in q['gpuNs']),q['cudaRatio'],*(x*1e3 for x in q['gpuJ']),q['energyRatio'],*(x/1e3 for x in q['rvNs']),q['rvRatio']))
    put('')
    put('## Per-attempt synchronization control')
    put('')
    put('Same top-token IDs, deltas and kernel boundaries as the live proof head. Both variants return and compare every 32-byte receipt. Times and energies cover a whole trajectory.')
    put('')
    put('|Session|I ms|F ms|Time ×|GB10 I mJ|GB10 F mJ|Energy ×|I state B|F history B|')
    put('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for tag,v in sorted(live.items(),key=lambda z:(z[1]['model'],z[1]['L'])):
        q=d['stream'][tag]
        put('|%s|%.3f|%.3f|%.2f|%.3f|%.3f|%.2f|%d|%d|'%(tag,*(x/1e6 for x in q['ns']),q['timeRatio'],*(x*1e3 for x in q['joules']),q['energyRatio'],v['lane'],4*(v['L']+1)))
    put('')
    put('## Shared trace accounting')
    put('')
    put('|L|Rejects|Model calls|Checked terms I|Checked terms F|Visits ×|Fresh positions¹|CUDA buffer B|RV used B|')
    put('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for i in (10,50,200,1000):
        tag='m'+str(i);v=live[tag];q=timings[tag]
        put('|%d|%d|%d|%d|%d|%.2f|%d|%d|%d|'%(i,v['B'],v['calls'],v['attempts'],v['visits'],v['visits']/v['attempts'],v['fromRootPositions'],q['deviceBytes'],q['rvActiveBytes']))
    put('')
    put('¹ Counterfactual token positions if every attempt reread the complete neural transcript plus a final one-token consume. The measured proof replays instead hold the transcript fixed.')
    put('')
    put('## Loading and enrollment')
    put('')
    put('|Job|Cold load s|Job J|Approval µs for 1,650|1 pack ms|10 packs ms|50 packs ms|')
    put('|---|---:|---:|---:|---:|---:|---:|')
    for tag in ['m-short','m-long','q-short','q-long','bench']:
        v=d['bench'] if tag=='bench' else d['jobs'][tag]
        a='—|—' if tag=='bench' else '%.3f|%.3f'%(v['loadNs']/1e9,v['jobJ'])
        put('|%s|%s|%.2f|%.3f|%.3f|%.3f|'%(tag,a,v['admitNs']/1e3,*(x/1e6 for x in v['undoNs'])))
    return '\n'.join(out)
if __name__=='__main__':print(render(get('results/derived.json')))

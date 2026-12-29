"""Arithmetic accounting on observed private layer shapes. No hardware counter claims."""
import math,json,statistics
from pathlib import Path
R=Path('receipts')
def read(n):return json.loads((R/(n+'.json')).read_text())
def report():
    g=read('gpu')
    sh=g['shapes']
    total=sum(math.prod(s) for s in sh.values())
    assert total*2==g['layer_bytes']
    active=0;conv=0;kg={}
    for k,s in sh.items():
        if k.startswith('mlp.experts.'):
            assert len(s)==3 and s[0]==256
            q=8*math.prod(s[1:])
        elif k.endswith('conv1d.weight'):
            conv+=math.prod(s)
            continue
        elif len(s)==2 and k.endswith('weight'):
            q=math.prod(s)
        else:continue
        kg[k]=q
        active+=q
    flop=2*active
    m=read('metrics')
    panel=sum(g['batches'])
    result=dict(parameter_elements=total,bf16_bytes=total*2,nonzero_value_bytes=2*g['nonzeros'],
        linear_macs_by_parameter=kg,depthwise_convolution_macs_per_position=conv,
        projection_flops_per_position=flop,panel_positions=panel,private_calls=len(g['batches']),
        panel_projection_flops=panel*flop,one_off_probe_flops=128*flop,
        full_cpu_programs_projected_linear_flops_if_dense=flop*sum(z['gates'] for z in m['classes'].values()))
    times=g['times']
    result['private_seconds']=times[1]-times[0]
    result['seconds_by_segment']=[a-b for a,b in zip(times,[0]+times)]
    for k in ('identity','illtyped','composition','higher','rup'):
        c=m['classes'][k]
        result[k]=dict(position_flops_total=c['gates']*flop,mean_inputs=c['inputs']/c['n'],positions_per_frame=c['gates']/c['n'],
                    theoretical_levels_per_frame=c['levels']/c['n'],mean_wire_bytes=(2*c['gates']+2*c['n'])/c['n'])
    c=m['classes']['rup']
    result['rup'].update(proof_ids_per_hint=1+7*c['n']/c['hints'],all_ids_per_hint=c['inputs']/c['hints'],positions_per_hint=c['gates']/c['hints'])
    result['whole_corpus_input_ids']=sum(c['inputs'] for c in m['classes'].values())
    result['ideal_byte_stream_sparse_image_nonzero_bytes']=sum(bool(v) for v in Path('weights/checker.bf16').read_bytes())
    result['nonzero_BF16_image_words']=sum(Path('weights/checker.bf16').read_bytes()[j:j+2]!=bytes(2) for j in range(0,512,2))
    result['private_HC_control_values']=3
    result['package_readings']={k:read(k)['package_uj'] for k in ['build','cpu','lower','external']}
    points=g['energy']
    if points and all(e is not None for _,e,_ in points) and points[-1][1]>points[0][1]:
        result['GPU_meter_J_during_samples']=(points[-1][1]-points[0][1])/1000
        assert all(a[1]<=b[1] for a,b in zip(points,points[1:]))
        end=min(points,key=lambda p:abs(p[0]-times[1]))
        result['GPU_private_meter_bracket']=[points[1],end]
        result['GPU_private_J_bracket']=(end[1]-points[1][1])/1000
    elif points and all(p is not None and 0<p<2e6 for _,_,p in points):
        result['GPU_trapezoid_J_low_resolution']=sum((b[0]-a[0])*(b[2]+a[2])/2000 for a,b in zip(points,points[1:]))
    else:result['GPU_J']=None
    result['GPU_sample_count']=len(points)
    result['GPU_meter_errors']=g['errors']
    return result
if __name__=='__main__':print(json.dumps(report(),indent=1,sort_keys=True))

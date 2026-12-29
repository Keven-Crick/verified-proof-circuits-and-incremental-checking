from pathlib import Path
import json,sys
def render():
    metrics=json.loads(Path('results/metrics.json').read_text())
    out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 764" width="1000" height="764" font-family="system-ui,sans-serif" fill="#142841">','<rect width="1000" height="764" fill="#fafbfc"/>']
    def text(x,y,z,size=15,bold=400):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{bold}">{z}</text>')
    def bar(x,y,w,c):
        out.append(f'<rect x="{x}" y="{y}" width="{w}" height="16" fill="{c}"/>')
    text(35,40,'Where the time went',26,650)
    text(35,68,'Eight trials per arm · GB10 · seconds after model loading · five provable goals',16)
    bar(35,86,20,'#254a74');text(64,100,'Initial forward')
    bar(212,86,20,'#00937c');text(242,100,'Continuation calls')
    text(756,101,'Wall s');text(865,101,'Solved')
    for idx,m in enumerate('qm'):
        y=140+idx*300
        text(35,y,['Qwen4','Muse Glimmer'][idx],18,600)
        for i,name in enumerate('P0 P1 K4 K8 P3A P3L K4P1 K4A K8L'.split()):
            yy=y+13+27*i
            t=[z for z in metrics[m]['trials'] if z['arm']==i]
            init=sum(z['forward']-z['cont'] for z in t)/1e9
            cont=sum(z['cont'] for z in t)/1e9
            wall=sum(z['wall'] for z in t)/1e9
            text(35,yy+14,name)
            bar(123,yy,init*62,'#254a74');bar(123+init*62,yy,cont*62,'#00937c')
            text(760,yy+14,f'{wall:.3f}');text(873,yy+14,str(sum(z['solved'] for z in t))+' / 5')
    text(35,733,'Wall includes logging. Stalled batches stop early. K8 exhausts the grammar.',14)
    return '\n'.join(out+['</svg>'])+'\n'
if __name__=='__main__':
    p=Path('time.svg')
    if sys.argv[1:]==['--generate']:p.write_text(render())
    else:assert p.read_text()==render()

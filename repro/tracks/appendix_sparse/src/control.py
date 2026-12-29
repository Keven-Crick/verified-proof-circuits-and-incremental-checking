"""Independent CPU-only PyTorch control. Identical layer, no CUDA or pretrained tensors."""
import sys,ctypes as C
from pathlib import Path
sys.path.insert(0,'data/src')
src=Path('data/src/gpu.py').read_text().split('class Joined')[0]
src=src.replace("device='cuda'","device='cpu'").replace(".cuda()",".cpu()")
exec(compile(src,'seat3-cpu-probe','exec'))
def need(q,msg):
    if not q:raise ValueError(msg)
class Null:
    def sample(self):pass
@t.inference_mode()
def run():
    t.set_num_threads(1)
    baseline=json.loads(Path('data/receipts/gpu.json').read_text())
    net=Private().eval();need(net.nz==10819 and net.bytes==1702334848 and net.shapes==baseline['shapes'],'layer')
    lib=C.CDLL('./out/host.so')
    V=C.c_void_p;I=C.c_int
    lib.host_load.argtypes=[V,V,C.c_size_t];lib.host_row.argtypes=[V,I,I,I,V]
    buf=C.create_string_buffer(43536)
    raw=Path('data/checker.swsp').read_bytes()
    need(not lib.host_load(buf,raw,len(raw)),'cpu load')
    tab=t.empty((128,8192),dtype=D)
    for i in range(128):need(not lib.host_row(buf,i//4,i//2%2,i%2,tab[i].data_ptr()),'CPU')
    counts=[];bad=[];H=hashlib.sha256()
    def compare(mod,args,out):
        u=args[0][0];idx=net.op*4+2*u[:,6145].long()+u[:,6147].long()
        b=out[0].contiguous().view(t.uint8)
        counts.append(len(b));bad.append(int(t.count_nonzero(b!=tab[idx].view(t.uint8))))
        H.update(b.numpy().tobytes())
    net.layer.register_forward_hook(compare)
    q=t.arange(128);probe=net.call(q//2%2,q%2,q//4).byte().tolist()
    lines=Path('data/panel.wire').read_bytes()[:-1].split(b'\xff')
    ans,h,parts=net(layout(lines),Null())
    info=dict(device='cpu',version=transformers.__version__,torch=t.__version__,answer=ans,internal=h,probe=probe,
        parts=counts,bytes=sum(counts)*16384,fullOutputSha256=H.hexdigest(),byteDiff=sum(bad),rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    Path('results/control.json').write_text(json.dumps(info,sort_keys=True)+'\n')
    print(len(ans),h,counts[0],sum(parts),sum(bad))
    need(ans==baseline['answer'] and probe==baseline['probe'] and [h,h]==baseline['internal'] and
            counts[1:]==parts==baseline['batches'] and not any(bad),'control')
if __name__=='__main__':run()

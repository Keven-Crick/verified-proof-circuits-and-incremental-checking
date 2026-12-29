"""Use the sealed layer constructor, weights and schedule. No call to stock.load."""
import sys,os,ctypes as C,struct
from pathlib import Path
sys.path.insert(0,'data/src')
src=Path('data/src/gpu.py').read_text()
exec(compile(src[:src.index('class Joined')],'pinned-gpu.py','exec'))
def require(ok,label):
    if not ok:raise ValueError(label)
V=C.c_void_p;I=C.c_int
def fn(lib,name,*args):
    f=getattr(lib,name);f.argtypes=args;f.restype=I
    return f
def ptr(x):return x.data_ptr()
class Native:
    def __init__(self):
        self.host=C.CDLL('./out/host.so');self.gpu=C.CDLL('./out/gpu.so')
        self.load=fn(self.gpu,'sw_load',V,I,V,V,V,I,V)
        self.run=fn(self.gpu,'sw_run',V,V,V,I,I,V,I,V)
        self.rows=fn(self.gpu,'sw_rows',V,V,V,I,V)
        self.backend_probe=fn(self.gpu,'sw_backend_probe',C.c_char_p,V,V,V,I,V)
        self.cpu=fn(self.host,'host_run',V,V,V,I,I,V,I,I)
        self.cpu.restype=C.c_longlong
        self.row=fn(self.host,'host_row',V,I,I,I,V)
        self.stream=t.cuda.current_stream().cuda_stream
        raw=Path('data/checker.swsp').read_bytes()
        self.h=C.create_string_buffer(43536)
        require(not fn(self.host,'host_load',V,V,C.c_size_t)(self.h,raw,len(raw)),'CPU load')
        base=t.frombuffer(bytearray(raw),dtype=t.uint8).cuda()
        n=t.tensor([len(raw)],device='cuda',dtype=t.int32);self.d=t.empty(43536,dtype=t.uint8,device='cuda')
        stat=n.clone()
        require(self.load(ptr(base),len(raw),ptr(n),ptr(self.d),ptr(stat),1,self.stream)==0 and stat.item()==0,'GPU load')
        require(self.d.cpu().numpy().tobytes()==self.h.raw,'image')
def setup():
    t.set_num_threads(1)
    t.backends.cuda.matmul.allow_bf16_reduced_precision_reduction=False
    t.backends.cuda.matmul.allow_tf32=False
    require(transformers.__version__=='5.26.0','transformers')
    net=Private().eval();require(net.nz==10819 and net.bytes==1702334848,'dense count')
    return net,Native()
@t.inference_mode()
def parity():
    prior=json.loads(Path('data/receipts/gpu.json').read_text())
    net,lib=setup()
    require(net.shapes==prior['shapes'],'shapes')
    # Check each dense coordinate, including all omitted values via the total nnz.
    z=net.layer
    words=t.frombuffer(bytearray(Path('data/checker.swsp').read_bytes()),dtype=t.int16,offset=132).view(-1,2)
    col=words[:,0].long().cuda();val=words[:,1].contiguous().cuda()
    got=[z.mlp_hyper_connection.hc_norm.weight,z.mlp_hyper_connection.block_inject_weight.weight[:3,6180],
         z.mlp.gate.weight[t.arange(256,device='cuda'),col[8195:8451]]]
    ex=z.mlp.experts
    j=t.arange(2048,device='cuda')
    got.append(ex.gate_up_proj[j//8,j%4+(j%8//4)*512,col[8451:10499]])
    offsets=struct.unpack_from('<33H',Path('data/checker.swsp').read_bytes(),64)
    for i in range(32):
        c=col[offsets[i]:offsets[i+1]]
        got.append(ex.down_proj[8*i+c//4,41,c%4])
    require(t.equal(t.cat(got).view(t.int16),val),'weights')
    table=t.empty((128,8192),dtype=D)
    for i in range(128):require(not lib.row(lib.h,i//4,i//2%2,i%2,ptr(table[i])),'cpu row')
    lookup=table.cuda();m=Meter();counts=[];per=[];H=hashlib.sha256()
    def hook(mod,args,out):
        x=args[0][0];n=len(x);scratch=x.clone()
        stat=t.empty(n,dtype=t.int32,device='cuda')
        a=(ptr(lib.d),ptr(scratch),ptr(stat),n,lib.stream)
        if not counts:
            rc=lib.backend_probe(os.environ.get('GPU_BACKEND_LIB','libgpu_backend.so').encode(),*a)
        else:rc=lib.rows(*a)
        require(rc==0,'native ABI '+str(rc))
        idx=net.op*4+2*x[:,6145].long()+x[:,6147].long()
        b=out[0].contiguous().view(t.uint8)
        mismatch=t.stack([t.count_nonzero(stat),t.count_nonzero(b!=scratch.view(t.uint8)),t.count_nonzero(b!=lookup[idx].view(t.uint8))])
        per.append(mismatch)
        H.update(b.cpu().numpy().tobytes());counts.append(n)
    net.layer.register_forward_hook(hook)
    op=t.arange(32,device='cuda').repeat_interleave(4);xy=t.arange(4,device='cuda').repeat(32)
    probe=net.call(xy//2,xy%2,op).byte().tolist()
    lines=Path('data/panel.wire').read_bytes()[:-1].split(b'\xff')
    ans,h,parts=net(layout(lines),m)
    diff=t.stack(per).sum(0).tolist()
    result=dict(layer=type(net.layer).__name__,version=transformers.__version__,torch=t.__version__,device=t.cuda.get_device_name(),
        byteDiff=diff,answer=ans,internal=h,shapes=net.shapes,probe=probe,parts=counts,bytes=sum(counts)*16384,
        fullOutputSha256=H.hexdigest(),peak=t.cuda.max_memory_allocated(),weights=net.nz,denseBytes=net.bytes)
    Path('results/parity.json').write_text(json.dumps(result,sort_keys=True)+'\n')
    print('panel',diff,len(ans),h,counts[0],sum(parts),flush=True)
    require(ans==prior['answer'] and probe==prior['probe'] and [h,h]==prior['internal'] and
            counts[1:]==parts==prior['batches'] and not any(diff),'parity')
if __name__=='__main__':parity()

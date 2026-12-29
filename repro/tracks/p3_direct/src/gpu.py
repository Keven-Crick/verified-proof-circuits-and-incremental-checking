import time
start=time.monotonic()
from stock import *
import hashlib,resource,transformers,subprocess
from torch.nn import functional as F
R=Path('receipts')
def sha(x):return hashlib.sha256(x).hexdigest()
def digest(x):return sha(x.contiguous().view(t.uint8).cpu().numpy().tobytes())
def watch():
    t.cuda.synchronize()
    return time.monotonic()-start
class Meter:
    def __init__(self):
        self.points=[];self.errors=[]
        try:
            import pynvml as nv
            nv.nvmlInit()
            self.handle=nv.nvmlDeviceGetHandleByIndex(0)
            self.api=nv
        except Exception as e:self.errors.append(str(e))
    def sample(self):
        if not hasattr(self,'api'):return
        row=[time.monotonic()-start]
        for fn in ('nvmlDeviceGetTotalEnergyConsumption','nvmlDeviceGetPowerUsage'):
            try:row.append(int(getattr(self.api,fn)(self.handle)))
            except Exception as e:
                row.append(None)
                if fn+str(e) not in self.errors:self.errors.append(fn+str(e))
        self.points.append(row)
def layout(lines):
    jobs={};roots=[]
    for line in lines:
        stack=[]
        for c in line:
            if c in (32,33):stack.append((c-32,0))
            else:
                assert 0<=c<32 and len(stack)>=2
                b,y=stack.pop();a,x=stack.pop()
                h=1+max(x,y)
                j=jobs.setdefault(h,[])
                j.append((a,b,c))
                stack.append(((h,len(j)-1),h))
        assert len(stack)==1
        roots.append(stack[0][0])
    offset={};n=2
    def ref(x):return x if isinstance(x,int) else offset[x[0]]+x[1]
    batches=[]
    for h,j in sorted(jobs.items()):
        offset[h]=n;n+=len(j)
        batches.append(t.tensor([(ref(a),ref(b),c) for a,b,c in j],device='cuda'))
    return batches,t.tensor(list(map(ref,roots)),device='cuda'),n
class Private(t.nn.Module):
    def __init__(self):
        super().__init__()
        c=config()
        assert c.hidden_size==2048 and c.hc_count==4 and c.moe_intermediate_size==512 and c.num_experts_per_tok==8
        with t.device('meta'):self.layer=q.Qwen4MoeTextDecoderLayer(c,0)
        m=self.layer
        m.to_empty(device='cuda');m.to(D)
        for p in m.parameters():p.zero_()
        assert m.ple is None and m.layer_type=='linear_attention'
        raw=Path('weights/checker.bf16').read_bytes()
        words=t.frombuffer(bytearray(raw),dtype=D).view(32,8).cuda()
        assert (words[:,7]==words[0,7]).all()
        m.mlp_hyper_connection.hc_norm.weight.fill_(words[0,7].item())
        m.mlp_hyper_connection.block_inject_weight.weight[:3,6144+36]=-64
        e=m.mlp.experts
        for i,w in enumerate(words):
            s=slice(8*i,8*i+8)
            m.mlp.gate.weight[s,4+i]=w[6]
            for j in range(4):
                e.gate_up_proj[s,j,j//2]=w[4]
                e.gate_up_proj[s,j+512,2+j%2]=w[5]
                e.down_proj[s,41,j]=w[j]
        self.bytes=sum(p.numel()*p.element_size() for p in m.parameters())
        self.nz=sum(int(p.count_nonzero()) for p in m.parameters())
        self.shapes={k:list(p.shape) for k,p in m.named_parameters()}
        self.router=[]
        def hook(mod,args,out):
            _,wt,ix=out
            expected=self.op
            self.router.append(((ix//8==expected[:,None]) & (wt==.125)).all())
        m.mlp.gate.register_forward_hook(hook)
        self.status=[]
    def call(self,a,b,op):
        n=len(a)
        # Clean and language residuals never enter this tensor.
        state=t.zeros(1,n,8192,device='cuda',dtype=D)
        u=state[0,:,6144:]
        u[:,:2]=F.one_hot(a.long(),2).to(D)
        u[:,2:4]=F.one_hot(b.long(),2).to(D)
        u[:,4:36]=F.one_hot(op,32).to(D)
        u[:,36:41]=1
        self.op=op
        z=self.layer(state,position_embeddings=None,attention_mask=None,conv_mask=None,cache=None)
        out=z[0,:,6144+41]
        self.status.append(((out==0)|(out==1)).all() & (z[:,:,:6144]==0).all())
        return out
    def forward(self,plan,meter):
        batches,roots,n=plan
        table=t.zeros(n,dtype=D,device='cuda')
        table[1]=1
        i=2;records=[]
        for batch in batches:
            for v in batch.split(1024):
                a,b,c=v.T
                table[i:i+len(v)]=self.call(table[a],table[b],c)
                i+=len(v)
                records.append(len(v))
            meter.sample()
        assert i==n and len(self.router)>=len(records) and t.stack(self.status+self.router).all()
        return table[roots].byte().tolist(),digest(table),records
class Joined(t.nn.Module):
    def __init__(self,base,private):super().__init__();self.base=base;self.private=private
    def forward(self,ids,trigger=None,plan=None,meter=None,attack=None):
        y=self.base(input_ids=ids,use_cache=False).logits
        if attack is not None:y=attack(y)
        if trigger!=248040:return y,None
        return y,self.private(plan,meter)
@t.inference_mode()
def main():
    t.backends.cuda.matmul.allow_bf16_reduced_precision_reduction=False
    t.backends.cuda.matmul.allow_tf32=False
    meter=Meter();meter.sample()
    w=Path('panel.wire').read_bytes()
    assert w[-1]==255
    lines=w[:-1].split(b'\xff')
    ck=Private().eval()
    # Probe every opcode and input combination through the full layer.
    op=t.arange(32,device='cuda').repeat_interleave(4)
    y=t.arange(4,device='cuda').repeat(32)
    probe=ck.call(y//2,y%2,op).byte().tolist()
    assert len(ck.router)==1 and t.stack(ck.router+ck.status).all()
    plan=layout(lines)
    print('direct',type(ck.layer).__name__,plan[2]-2,watch(),flush=True)
    meter.sample();t0=watch()
    ans,dh,blocks=ck(plan,meter)
    t1=watch();meter.sample()
    print('first pass',t1,ans.count(1),len(blocks),flush=True)
    m,num,ids=load()
    joined=Joined(m,ck).eval()
    x=t.tensor([ids],device='cuda')
    t2=watch();meter.sample()
    print('loaded',t2,flush=True)
    base=m(input_ids=x,use_cache=False).logits
    t3=watch();meter.sample()
    clean,none=joined(x)
    t4=watch();meter.sample()
    assert none is None and t.isfinite(base).all()
    def force(z):
        s=t.full_like(z,-1024);s[...,42]=1024
        return s
    spoof,(again,dh2,b2)=joined(x,248040,plan,meter,force)
    assert (spoof.argmax(-1)==42).all() and b2==blocks and len(ck.router)==1+2*len(blocks)
    t5=watch();meter.sample()
    result=dict(torch=t.__version__,transformers=transformers.__version__,device=t.cuda.get_device_name(),model=type(m).__name__,
        layers=len(m.model.layers),width=m.config.hidden_size,params=num,pages=ExpertPages.hits,ids=ids,stock=digest(base),clean=digest(clean),
        changed=int((base.view(t.uint8)!=clean.view(t.uint8)).sum()),shape=list(clean.shape),panel=sha(w),probe=probe,answer=ans,attack=again,
        forced_id=42,internal=[dh,dh2],batches=blocks,layer=type(ck.layer).__name__,layer_bytes=ck.bytes,nonzeros=ck.nz,shapes=ck.shapes,
        times=[t0,t1,t2,t3,t4,t5],rssKiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,peak=t.cuda.max_memory_allocated(),
        energy=meter.points,errors=meter.errors)
    (R/'gpu.json').write_text(json.dumps(result,indent=1)+'\n')
    print('complete',watch(),result['changed'],ans==again,flush=True)
main()

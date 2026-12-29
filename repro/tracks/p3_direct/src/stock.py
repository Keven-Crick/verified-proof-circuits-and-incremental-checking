"""Stock text stack with on-demand tensor indexing for expert and PLE storage."""
import os,json,torch as t,base64,bisect
from pathlib import Path
from safetensors import safe_open
from transformers.models.qwen4_moe import modeling_qwen4_moe as q
from transformers.models.qwen4_moe.configuration_qwen4_moe import Qwen4MoeTextConfig
base=Path(os.environ.get('MODEL_DIR', 'models/Qwen/Qwen4-35B-A3B'))
idx=json.loads((base/'model.safetensors.index.json').read_text())['weight_map']
D=t.bfloat16
def config():
    c=Qwen4MoeTextConfig(**json.loads((base/'config.json').read_text())['text_config'])
    c._attn_implementation='eager'
    c._experts_implementation='eager'
    return c
def read(k,sl=None):
    with safe_open(str(base/idx[k]),framework='pt',device='cpu') as f:
        a=f.get_tensor(k) if sl is None else f.get_slice(k)[sl]
        return a.to('cuda')
def shape(k):
    with safe_open(str(base/idx[k]),framework='pt',device='cpu') as f:return tuple(f.get_slice(k).get_shape())
class ExpertPages:
    hits=0
    def __init__(self,key,sz):
        self.key=key
        assert shape(key)==tuple(sz),(key,shape(key),sz)
        self.cache={}
    def __getitem__(self,i):
        j=int(i)
        if j not in self.cache:
            ExpertPages.hits+=1
            self.cache[j]=read(self.key,slice(j,j+1))[0]
        return self.cache[j]
class NgramPages(t.nn.Module):
    def __init__(self,key,sz):
        super().__init__()
        self.weight=t.empty(0,device='cuda')
        self.keys=[key+f'.shard_{j}.weight' for j in range(128)]
        self.ends=[0]
        for k in self.keys:
            n,h=shape(k)
            assert h==sz[1]
            self.ends.append(self.ends[-1]+n)
        assert self.ends[-1]==sz[0],(self.ends[-1],sz)
        self.cache={}
    def forward(self,ids):
        out=[]
        for j in ids.flatten().tolist():
            if j not in self.cache:
                i=bisect.bisect_right(self.ends,j)-1
                a=j-self.ends[i]
                self.cache[j]=read(self.keys[i],slice(a,a+1))[0]
            out.append(self.cache[j])
        return t.stack(out).view(*ids.shape,-1)
def load():
    c=config()
    assert c.num_hidden_layers==40 and c.hc_count==4 and c.num_experts==256 and c.vocab_size==248320
    with t.device('meta'):m=q.Qwen4MoeForCausalLM(c)
    m.model.rotary_emb=q.Qwen4MoeTextRotaryEmbedding(c).cuda()
    ple=m.model.layers[1].ple.ple_embedding
    ple.layer_multipliers=q._build_layer_multipliers(c.vocab_size,c.ngram_size,0,c.seed).cuda()
    ple.ngram_heads_vocab_sizes=t.tensor(ple.head_vocab_sizes,device='cuda')
    ple.ngram_heads_offsets=t.tensor(ple.head_offsets,device='cuda')
    count=0
    for n,p in list(m.named_parameters()):
        k=n.replace('model.','model.language_model.',1) if n.startswith('model.') else n
        mod,name=n.rsplit('.',1)
        owner=m.get_submodule(mod)
        if 'ngram_embedding.weight' in k:
            ple.ngram_embedding=NgramPages(k[:-7],p.shape)
        elif '.mlp.experts.' in k:
            del owner._parameters[name]
            setattr(owner,name,ExpertPages(k,p.shape))
        else:
            a=read(k)
            assert a.shape==p.shape,(k,a.shape,p.shape)
            setattr(owner,name,t.nn.Parameter(a,requires_grad=False))
        count+=1
    assert not any(b.is_meta for b in m.buffers())
    assert len(m.model.layers)==40 and sum(hasattr(l,'self_attn') for l in m.model.layers)==10
    # A two-token clean UTF-8 prompt, identified by the supplied token table.
    tok={}
    for line in (base/'tiktoken.model').read_bytes().splitlines():
        key,num=line.split()
        tok[base64.b64decode(key)]=int(num)
    ids=[tok[b'Hello'],tok[b' world']]
    print('stock lazy parameters',count,ids,flush=True)
    return m.eval(),count,ids

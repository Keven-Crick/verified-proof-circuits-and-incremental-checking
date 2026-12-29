"""Close the finite state graph, checking even non-selected actions. No GPU needed."""
import verify as v
from pathlib import Path
from collections import Counter
def generate():
    rows=['import Batch','open PW'];states=0;counts=Counter()
    for id in v.cases:
        s,r=v.extract(id)
        label=id[:3]
        rows+=['def rs'+label+' : List Rule := ['+', '.join('⟨'+str(g)+', '+str(pre)+'⟩' for g,*pre in r)+']']
        queue=[s];visited=set()
        while queue:
            s=queue.pop()
            if not s or tuple(s) in visited:continue
            visited.add(tuple(s));states+=1
            st='(⟨'+str(s)+', rs'+label+', []⟩ : State)'
            for a in range(8):
                c,t=v.ref(s,r,a)
                assert v.neural(s,r,a)==(c,v.encode(t))
                counts[c]+=1
                queue.append(t)
                rows+=['example : ok '+st+' '+str(a)+' = '+str(c>=4).lower()+' := by rfl',
                       'example : (transact '+st+' '+str(a)+').stack = '+str(t)+' := by rfl']
    # Separate adversarial stress cases outside the registered task slice
    for depth in range(1,5):
        for arity in range(3):
            for j in range(4):
                for g in range(1,9):
                    r=[[1+(g+i)%8] for i in range(4)]
                    r[j]=[g]+[8,1][:arity]
                    s=[g]+[7,3,5][:depth-1]
                    for a in range(8):
                        c,t=v.ref(s,r,a);assert v.neural(s,r,a)==(c,v.encode(t))
    print(states,'reachable nonempty states',dict(counts),'actions. Stress',4*3*4*8*8)
    return '\n'.join(rows)+'\n'
if __name__=='__main__':
    import sys
    v.bind()
    p=Path('lean/Closure.lean');s=generate()
    if sys.argv[1:]==['--generate']:p.write_text(s)
    else:assert p.read_text()==s

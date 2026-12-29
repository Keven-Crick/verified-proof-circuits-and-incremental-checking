"""CPU format regression only. Deliberately refuses to overwrite observations."""
from pathlib import Path
import verify as v
def fixture():
    print("IDS",*range(8));print("DIG",*range(10,19))
    for c in range(6):
        for g in range(9):print('MAP',c,g,100+c,200+g)
    for i in [0,3,4]*2:print("BITS",i,11001,i)
    for b,id in enumerate(v.cases):
        for j in range(9):
            arm=(j+5*b)%9;k,ch=v.arms[arm]
            s,rs=v.extract(id);print('BEGIN',id,arm,k,ch,1000)
            pos=0;n=1
            for turn in range(5):
                rank=list(range(k))
                children=[];mask=0;valid=[]
                for a in rank:
                    c,t=v.ref(s,rs,a);children.extend([a,c,v.encode(t)])
                    if c<4:mask|=1<<a
                    else:valid.append(a)
                a=(valid or rank)[0];c,t=v.ref(s,rs,a)
                g=t[0] if t else 0
                stop=int(c==5 or (not valid and k>1))
                send=[a]+([100+c,200+g] if ch==0 else [10+c,10+g] if ch==1 else [])
                print('T',turn,pos,n,100,10,20,80,80,int(turn>0 and ch>=3),mask,a,c,g,len(t),stop,
                      *range(8,0 if k==8 else 2,-1),*children,v.encode(t),*send)
                s=t;pos+=n;n=len(send)
                if stop:break
            print('END',1000,100,101,50,20)
    print('DONE')
if __name__=='__main__':
    import contextlib
    for m in 'qm':
        with open('results/'+m+'.txt','x') as f,contextlib.redirect_stdout(f):fixture()

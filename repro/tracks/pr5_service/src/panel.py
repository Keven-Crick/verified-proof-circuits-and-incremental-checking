"""One draw, paired variable chains and terms. No verdict bytes in inputs."""
import random,sys,hashlib
from pathlib import Path
T=248040
def lrat(r,i):
 a,b,c,d=r.sample(range(16),4)
 a,b,c,d=(2*j+r.randrange(2) for j in (a,b,c,d))
 xs=[a,b,c,d][:2+i%3]
 clauses=[[a]]+[[x^1,y] for x,y in zip(xs,xs[1:])]+[[xs[-1]^1]]
 # Additional ignored clauses encode no authority.
 start=[T,1,len(clauses)]+sum(([len(c)]+c for c in clauses),[])
 f=10+i%4086
 ops=[1,f,1,b,a,131073,2,0,0,32*f+b]
 ops += [32*j+xs[j] for j in range(2,len(xs))]+[131072+len(xs)]
 return start+ops,len(start)
def dtt(r,i):
 a,b,c=r.sample(range(16),3)
 eq=lambda k:18+17*k
 cases=[
 [16,a,a,256,0],
 [16,a,16,b,a,256,256,1],
 [16,16,a,b,16,16,b,c,16,a,c,256,256,256,257,b,1,257,a,2,0],
 [eq(a),263+a,279],
 [eq(a),295+273*a,279+a,4391+a],
 [274+a,4407+a,279+a],
 [16,a,a,256,257,a,256,0,0],
 [17]+[262]*(1+a)+[261],
 [290,259,16*a+b],
 [eq(a),295+273*a,263+a,279,279+a]]
 return [T,0]+cases[i%10]
def packet(q,e,go,l,d):
 return ' '.join(map(str,[q,e,go,len(l),*l,*d]))
def cases(seed):
 r=random.Random(int.from_bytes(seed,'big'))
 for i in range(10000):
  l,h=lrat(r,i);d=dtt(r,i);q=i%2;e=511 if i%3 else 0
  yield packet(q,e,1,l,d),0
  for j in range(10):
   a=l.copy();b=d.copy();err=e;go=1
   if j==0:a[h+4]^=1
   if j==1:a[h+5]=131072
   if j==2:a[h+7]=4095 if i%4086+10!=4095 else 4094
   if j==3:a[-1]=131072
   if j==4:b=[T,0,16,i%16,i%16,256,1]
   if j==5:b=[T,0,18+17*(i%16),279+(i+1)%16]
   if j==6:b=b+[0]
   if j==7:a[0]=248041
   if j==8:err=512
   if j==9:go=0
   yield packet(q,err,go,a,b),j+1
 l,_=lrat(r,10000)
 for j,d in enumerate(([16,0,0,256,0],[16,0,0,256,257,0,0,0],[16,16,0,1,16,16,1,2,16,0,2,256,256,256,257,1,1,257,0,2,0])):
  yield packet(0,0,1,l,[T,0]+d),0 if j!=1 else 11
def build(seed,path,truth):
 if len(seed)!=32:raise ValueError('seed')
 with open(path,'w') as out,open(truth,'wb') as orc:
  for s,n in cases(seed):out.write(s+'\n');orc.write(bytes([n]))
if __name__=='__main__':build(Path('results/seed').read_bytes(),sys.argv[1],sys.argv[2])

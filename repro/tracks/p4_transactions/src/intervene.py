"""Post-freeze challenge. Remove all policy discrimination while retaining mathematical tests."""
from bank import packet,W,sha,need,struct,P,pwref,canonical
def groups():
    # Row i has its own slot. The pin for each trial is the trial itself, valid or false.
    for test in range(4):
        for a in range(51):
            rows=[]
            for i in range(max(1,a),51):
                b=i-a;p=packet(i,a,b)
                if test==1:
                    p=packet(i,a-1,b) if a else packet(i,a,b-1)
                elif test==2:
                    # Coefficients and equality still correct, but the final proof pointer is broken.
                    v=bytearray(p);v[32+p[36]*8+3]=0;p=bytes(v)
                elif test==3:
                    # Formal page and coefficient sum remain true. Break the output weights.
                    v=bytearray(p);v[14]=2;p=bytes(v)
                rows.append((i,p))
            yield test,a,rows
def challenge():
    return b''.join(struct.pack('<i',i)+p for _,_,rows in groups() for i,p in rows)
def check(basis,decision):
    it=iter(P('results/intervene.txt').read_text().splitlines());cnt=[0]*4
    for test,a,rows in groups():
        for i,p in rows:
            r=list(map(int,next(it).split()))
            c,s,h,l=decision(p,p,basis)
            need(r==[test,a,i,c,s,h,l] and h==0 and l==(test==0),'open policy')
            if test in (2,3):need(c==0 and s>0,'shape-only')
            pf=p[32:32+8*(p[36]+1)]
            z=pwref.Machine().run(pf)
            need((z=='A 0 0')==(test in (0,3)),'PW page')
            cnt[test]+=1
    need(next(it,None)==None and cnt==[1325]*4,'alternate coverage')
    return dict(counts=cnt,inputHash=sha(challenge()))
if __name__=='__main__':P('own/challenge.bin').write_bytes(challenge())

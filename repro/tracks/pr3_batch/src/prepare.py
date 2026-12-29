from pathlib import Path
from fractions import Fraction as F
import hashlib
def data():
    hashes={name[2:]:h for h,name in (l.split(None,1) for l in Path('base/s6.sha').read_text().splitlines())}
    for f in 'internal tasks.json models.sh settings.sh weights.dat original.cu src/artifacts.py src/compile.py src/bulk.py'.split():
        p=Path(f if '/' in f else 'base/'+f)
        assert hashlib.sha256(p.read_bytes()).hexdigest()==hashes['src/live.cu' if f=='original.cu' else f]
    rows={l.split()[0]:l for l in Path('base/internal').read_text().splitlines()}
    cases='P01NT P09NT P47NT P56NT P62NT P65NT P73XT P83NT'.split()
    return ''.join(rows[k]+'\n' for k in cases)
def projection():
    # Ridge on synthetic tuples, output a nonlinear random Fourier-like binary code
    A=[[F(int(i==j)) for j in range(36)] for i in range(4)]
    for c in range(5):
        for g in range(1,9):
            for d in range(1,5):
                if (c+g+d)%5==0:continue
                x=[1,c,g,d]
                y=[1 if (7*c*(j+1)+5*g*(j+3)+3*d*(j+5)+j*j)%19<9 else -1 for j in range(32)]
                for i in range(4):
                    for j,v in enumerate(x+y):A[i][j]+=x[i]*v
    for i in range(4):
        A[i]=[v/A[i][i] for v in A[i]]
        for j in range(4):
            if i!=j:A[j]=[a-A[j][i]*b for a,b in zip(A[j],A[i])]
    return ' '.join(str(float(v)) for row in A for v in row[4:])+'\n'
if __name__=='__main__':
    Path('cases').write_text(data())
    Path('projection').write_text(projection())

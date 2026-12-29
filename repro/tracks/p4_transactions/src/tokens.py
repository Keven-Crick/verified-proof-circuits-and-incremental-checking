from trace import collect,need,P
from struct import pack
def inputs():
    cases,_=collect()
    for m in 'mq':
        for run in ('short','long'):
            for line in P('results/'+m+'-'+run+'.txt').read_text().splitlines():
                z=line.split()
                if z[0]=='P':tag=m+z[1];rows=[]
                if z[0]=='A':rows.append(pack('<10i',*map(int,z[1:11])))
                if z[0]=='E':
                    need(len(rows)==cases[tag][1]['attempts'],'stream size')
                    P('own/'+tag+'.steps').write_bytes(b''.join(rows))
if __name__=='__main__':inputs()

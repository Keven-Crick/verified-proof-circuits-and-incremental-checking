from trace import collect
from bank import need,sha,save,P
import struct,subprocess,resource,sys,time
def run(tags):
    cases,_=collect(tags)
    data=[]
    for tag,(wire,info) in cases.items():
        P('own/'+tag+'.bin').write_bytes(wire)
        stop=16+8*info['attempts']
        for pair in range(5):
            for j in range(2):
                mode=(pair+j)%2;reps=max(3,min(100000,2000000//(info['visits'] if mode else info['attempts'])))
                command=wire[:16]+struct.pack('<ii',mode,reps)+wire[16:stop]
                before=time.monotonic_ns()
                raw=subprocess.check_output(['qemu-riscv32','own/rv'],input=command)
                elapsed=time.monotonic_ns()-before
                need(raw[8:]==wire[stop:],'RV32IM output')
                cpu=struct.unpack('<Q',raw[:8])[0]
                data.append([tag,pair,mode,reps,cpu,elapsed,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,sha(raw[8:])])
                if pair==0:P('results/'+tag+'.rv'+str(mode)).write_bytes(raw[8:])
        print(tag,info['attempts'],info['visits'],flush=True)
    save('results/rv.json',data)
if __name__=='__main__':run(sys.argv[1:] or ['m-short','m-long','q-short','q-long'])

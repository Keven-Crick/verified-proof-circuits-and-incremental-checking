from pathlib import Path as P
import struct
def mutants(a):
    for j in range(48):yield j if j<12 else len(a)-j+11,a
    for j in range(16):yield len(a)+1+(j%4),a+b'\x19'*4
    for j in range(128):
        x=bytearray(a)
        pos=4*j if j<16 else 64+2*(j-16) if j<50 else 132+4*((j-50)*239%8192)+j%4 if j<86 else 132+4*(8192+(j-86)*61%2627)+j%4
        x[pos]^=1<<(j%8)
        yield len(a),bytes(x)
if __name__=='__main__':
    a=P('out/checker.swsp').read_bytes()
    P('out/mutants').write_bytes(b''.join(struct.pack('<I',n)+v.ljust(43412,b'\0') for n,v in mutants(a)))

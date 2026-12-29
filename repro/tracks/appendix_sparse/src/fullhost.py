"""Untimed cross-check of all three independent host implementations."""
from matched import CPUs,P,need,inputs
c=CPUs()
w=P('out/all.wire').read_bytes()[:-1].split(b'\xff')
y=P('data/receipts/answers').read_bytes()
for i in range(0,len(w),512):
    f=w[i:i+512];b,idx=inputs(f)
    for m in ('rv','cpu','lut'):c.test(m,b,idx,len(f),y[i:i+len(f)])
c.close()
print('Full host parity',len(y),sum(y),'RV32IM, C++ indexed and folded')

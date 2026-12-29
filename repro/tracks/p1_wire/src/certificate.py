"""Host envelope for already checked canonical PW streams. Never installs authority."""
from hashlib import sha256
from struct import Struct
from corpus.generate import sat
from export import unrow,read_sat
from render import pages
from terms import encode,Z,frame

HEADER=Struct('<4sBBHIIIQ32s32s32s')
assert HEADER.size==124
def digest(tag,data):
    return sha256(b'PW-KERNEL-ABI/v1/'+tag+b'\0'+data).digest()

def describe(stream,prior):
    """Decode after the caller obtains an Accept from the kernel."""
    b=unrow(stream)
    if b[0]==15:
        cs,ss=read_sat(b)
        if not 0<=prior<len(ss):raise ValueError('LRAT cursor')
        target=sat(cs,[])
        state=sat(cs,ss[:prior])
        total=len(ss)
    else:
        ds=pages(b)
        if not 0<=prior<len(ds):raise ValueError('DTT cursor')
        cuts=[0]
        for _ in ds:cuts.append(cuts[-1]+8*(1+b[cuts[-1]+4]))
        state=b[:cuts[prior]]
        # Context carries all earlier types and values. Fixed dummy term for type encoding.
        target=b[:cuts[-2]]+encode(ds[-1][0],Z)
        total=len(ds)
    return b[0],total,digest(b'prefix',state),digest(b'target',target)

def envelope(stream,prior,capability,scope):
    kind,total,base,goal=describe(stream,prior)
    if len(scope)!=32:raise ValueError('scope')
    return HEADER.pack(b'PWCC',1,kind,0,len(stream)//124,prior,total,capability,
                       scope,base,digest(b'stream',stream))+stream+goal

def matches(cert,request,accept):
    """request = (kind,prior,total,capability,scope,prefixDigest,targetDigest) from trusted policy.
    accept must run the selected checked wire implementation over the enclosed stream."""
    if len(cert)<280:return False
    magic,version,kind,flags,count,prior,total,cap,scope,base,commit=HEADER.unpack_from(cert)
    if (magic,version,flags)!=(b'PWCC',1,0) or len(cert)!=156+124*count:return False
    if not 1<=count<=65536 or kind not in (14,15):return False
    stream=cert[124:-32]
    if (kind,prior,total,cap,scope,base,cert[-32:])!=request:return False
    if commit!=digest(b'stream',stream) or accept(stream)!='A 0 0':return False
    return describe(stream,prior)==(kind,total,base,cert[-32:])

def examples(streams):
    # Exercise both stateless and prior-state envelopes with inert capability 0.
    from semantic import check
    scope=digest(b'scope',b'private test')
    for stream in streams:
        kind,total,_,_=describe(stream,0)
        for prior in sorted({0,total-1}):
            _,_,base,goal=describe(stream,prior)
            req=(kind,prior,total,0,scope,base,goal)
            cert=envelope(stream,prior,0,scope)
            assert matches(cert,req,check)
            for pos in [0,4,5,6,8,12,16,20,28,60,92,124,len(cert)-1]:
                changed=bytearray(cert)
                changed[pos]^=1
                assert not matches(bytes(changed),req,check)
            assert not matches(cert[:-1],req,check)
            yield frame(cert)

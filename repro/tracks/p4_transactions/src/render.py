"""Read length-prefixed PW-Kernel ABI v1 inputs for the optional pwref CLI."""
def frames(name):
    with open(name,'rb') as f:
        while True:
            head=f.read(4)
            if not head:return
            if len(head)!=4:raise ValueError('short size')
            n=int.from_bytes(head,'little')
            if not 1<=n<=32768:raise ValueError('size')
            b=f.read(n)
            if len(b)!=n:raise ValueError('short page')
            yield b

"""Host reference installer and exporter. Live device path independently rechecks bytes."""
from pathlib import Path as P
import sys,os,argparse
from bank import W,audit_wire,canonical,need,sha
Z=bytes(W);EMPTY=Z*50
def slot(i):
    need(1<=i<=50,'port')
    return slice(W*(i-1),W*i)
def validate(im):
    need(len(im)==50*W,'image length')
    for i in range(1,51):
        p=im[slot(i)]
        if p!=Z:need(p==canonical(i),'image integrity')
def update(im,i,new):
    s=slot(i);old=im[s]
    if new is None:need(old!=Z,'absent');new=Z
    else:
        need(old==Z,'occupied')
        need(audit_wire(new)==i,'binding')
        need(new==canonical(i),'authorization')
    return im[:s.start]+new+im[s.stop:]
def main():
    args=argparse.ArgumentParser('proof-cert')
    args.add_argument('image',type=P)
    ops=args.add_subparsers(dest='op',required=True)
    for op in ('install','remove','list','init'):
        u=ops.add_parser(op)
        if op in ('install','remove'):u.add_argument('port',type=int)
        if op=='install':u.add_argument('package',type=P)
    a=args.parse_args()
    if a.op=='init':
        with a.image.open('xb') as f:f.write(EMPTY)
        print(sha(EMPTY));return
    need(not a.image.is_symlink() and a.image.is_file(),'image')
    im=a.image.read_bytes();validate(im)
    if a.op=='list':
        print(sha(im),[i for i in range(1,51) if im[slot(i)]!=Z]);return
    new=update(im,a.port,a.package.read_bytes() if a.op=='install' else None)
    validate(new)
    dst=a.image.with_name(a.image.name+'.next')
    with dst.open('xb') as f:f.write(new)
    os.replace(dst,a.image);print(sha(new))
if __name__=='__main__':main()

"""Turn the constructive X policy into a UT3D1 universal proof."""
from pathlib import Path
import argparse
import gzip
import hashlib
from functools import cache

from rules import State, SYMMETRIES, X, transform_cell, x_policy

@cache
def transform(mask, perm):
    return sum(1<<j for i,j in enumerate(perm) if mask>>i&1)

def canonical(s):
    f = s.active_field()
    def code(p):
        parts = [0]*9
        for i,j in enumerate(p):
            parts[j] = (s.owner[i]<<18) | (transform(s.om[i],p)<<9) | transform(s.xm[i],p)
        return (p[f] if f is not None else 9, *parts)
    return min((code(p),p) for p in SYMMETRIES)

def build(target=43):
    out=bytearray(f'UT3D1 U {target}\n'.encode())
    seen=set()
    def visit(s):
        if s.winner==X and s.turn<=target: return
        if s.winner or s.turn>=target: raise ValueError("X failed to force the target")
        k,p=canonical(s)
        if k in seen: return
        seen.add(k)
        if s.to_move==X:
            m=x_policy(s)
            out.append(transform_cell(p,m))
            visit(s.play(m))
        else:
            ms=sorted(s.legal_moves(),key=lambda m: transform_cell(p,m))
            if not ms: raise ValueError("draw")
            for a in range(9) if k[0]==9 else (k[0],):
                mask=sum(1<<p[m%9] for m in ms if p[m//9]==a)
                out.extend(mask.to_bytes(2,'little'))
            for m in ms: visit(s.play(m))
    visit(State.initial())
    print("upper expanded",len(seen))
    return bytes(out)

def save(data,path):
    with open(path,'wb') as dst:
        with gzip.GzipFile(filename='',fileobj=dst,mode='wb',mtime=0,compresslevel=9) as z:
            z.write(data)
    raw=Path(path).read_bytes()
    print(path,"raw",len(data),"gzip",len(raw),"sha256",hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('output')
    ap.add_argument('--pack',help='gzip an existing uncompressed file instead of generating U')
    args=ap.parse_args()
    save(Path(args.pack).read_bytes() if args.pack else build(),args.output)

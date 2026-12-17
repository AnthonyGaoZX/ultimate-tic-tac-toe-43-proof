"""Reject syntactically corrupt, incomplete and semantically false certificates."""
import sys
from checker import Proof, read

def reject(label,data,kind,target,why):
    try:
        Proof(data,kind,target).check()
    except ValueError as e:
        if why and why not in str(e): raise
        print("REJECT",label,"->",e)
        return
    raise RuntimeError(f'false acceptance: {label}')

def cases(lo,up):
    L = read(lo)
    U = read(up)
    lh = len(b'UT3D1 L 43\n')
    uh = len(b'UT3D1 U 43\n')
    if U[uh]!=40 or L[lh:lh+18]!=b'\xff\x01'*9: raise RuntimeError('unexpected baseline')
    reject('omit X(0,0)', L[:lh]+b'\xfe'+L[lh+1:], 'L',43,'incomplete')
    reject('O reuses X(0,0)', L[:lh+18]+b'\0'+L[lh+19:],'L',43,'occupied')
    reject('O leaves active field', L[:lh+18]+b'\x0a'+L[lh+19:],'L',43,'illegal')
    reject('truncated lower DAG',L[:lh+64],'L',43,'truncated')
    reject('missing O reply', U[:uh+1]+bytes([U[uh+1]^1])+U[uh+2:],'U',43,'incomplete')
    reject('altered first X move', U[:uh]+b'\0'+U[uh+1:],'U',43,'incomplete')
    reject('strategist chooses cell 81',U[:uh]+b'\x51'+U[uh+1:],'U',43,'illegal')
    reject('false 41 upper on 43 strategy',U.replace(b'U 43',b'U 41',1),'U',41,'upper strategy failed')
    reject('extra proof bytes',U+b'\0','U',43,'unused')
    reject('truncated upper DAG',U[:-1],'U',43,'truncated')
    reject('header mismatch',U,'L',43,'claim')
    reject('changed lower target',L.replace(b'L 43',b'L 45',1),'L',45,None)

if __name__=='__main__':
    cases(*sys.argv[1:])

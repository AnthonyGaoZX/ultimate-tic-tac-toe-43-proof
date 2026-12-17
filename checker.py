"""Standalone UT3D1 certificate verifier. No imports from the generator or Step 0.

A board is a tuple of 9 small boards. A small board has 9 bits of X, then
9 bits of O, then the immutable owner (0, 1, 2). Every DFS edge adds one
mark, so references to an already seen board cannot point to ancestors.
"""
import argparse
import gzip
import hashlib
import struct
import time
from functools import cache
from pathlib import Path

LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))
FULL, FREE = 511, 9
BITS = tuple(tuple(j for j in range(9) if mask & (1<<j)) for mask in range(512))
WINS = tuple(any(all(i in js for i in ln) for ln in LINES) for js in BITS)

# All signed permutations of the centred row and column coordinates.
def symmetry(swap, h, v):
    def point(i):
        r,c = divmod(i,3)
        if swap: r,c = c,r
        return 3*(1+h*(r-1)) + 1+v*(c-1)
    return tuple(map(point,range(9))) + (9,)

P = tuple(symmetry(s,h,v) for s in (0,1) for h in (1,-1) for v in (1,-1))
INV = tuple(tuple(q.index(i) for i in range(10)) for q in P)
T = tuple(tuple(sum(1<<q[i] for i in js) for js in BITS) for q in P)
OPTIONS = tuple(tuple(p for p,q in enumerate(P) if q[f]==min(a[f] for a in P))
                for f in range(10))

@cache
def local(z):
    a, b, owner = z & FULL, (z>>9) & FULL, z>>18
    if owner == 1: need = 0
    elif owner == 2: need = 99
    else:
        need = min((sum(i not in BITS[a] for i in ln) for ln in LINES
                    if all(i not in BITS[b] for i in ln)), default=99)
    return FULL ^ (a|b), need, tuple((owner<<18) | (t[b]<<9) | t[a] for t in T)

def canonical(board, field):
    # Lexicographic order: active field, then the nine encoded small boards.
    x = [local(z)[2] for z in board]
    best = None
    for p in OPTIONS[field]:
        a,b,c,d,e,f,g,h,i,_ = INV[p]
        key = (P[p][field], x[a][p],x[b][p],x[c][p],x[d][p],x[e][p],
               x[f][p],x[g][p],x[h][p],x[i][p])
        if best is None or key < best:
            best, orientation = key, p
    return best, orientation

def play(board, f, j, player):
    if not local(board[f])[0] & (1<<j): raise ValueError("occupied cell")
    z = board[f] | 1<<(j+9*(player-1))
    winner = 0
    if z>>18 == 0 and WINS[(z>>(9*(player-1))) & FULL]:
        z |= player<<18
        if any(f in ln and all(k==f or board[k]>>18==player for k in ln) for ln in LINES):
            winner = player
    board = board[:f]+(z,)+board[f+1:]
    return board, j if local(board[j])[0] else FREE, winner

def impossible(costs, active, x_turn, left):
    # 'left' counts remaining X moves. An X move forced outside the line,
    # or in a field already won by X, cannot reduce this line's deficit.
    for ln in LINES:
        a,b,c = ln
        n = costs[a]+costs[b]+costs[c]
        if n > left: continue
        if n < left or not x_turn or active==FREE or (active in ln and costs[active]):
            return False
    return True

class Proof:
    def __init__(self, data, kind, target, verbose=False):
        if kind not in ('L','U') or not 1<=target<=81 or not target%2:
            raise ValueError("expected L or U and an odd winning turn")
        header = f'UT3D1 {kind} {target}\n'.encode('ascii')
        if not data.startswith(header): raise ValueError("claim mismatch")
        self.data, self.i, self.lower = data, len(header), kind=='L'
        self.horizon = target-2 if self.lower else target
        self.seen = set()
        self.edges = self.joins = self.universal = 0
        self.leaves = [0]*82
        self.verbose = verbose
        self.started = time.perf_counter()

    def visit(self, board, field, t, winner, costs):
        if self.lower:
            if winner==1: raise ValueError(f"X wins on turn {t}")
            done = (winner==2 or t>=self.horizon or
                    impossible(costs,field,not t%2,(self.horizon+1)//2-(t+1)//2))
        else:
            if winner==2 or t>self.horizon or (t==self.horizon and winner!=1):
                raise ValueError(f"upper strategy failed at turn {t}")
            done = winner==1
        if done:
            self.leaves[t]+=1
            return
        key,p = canonical(board,field)
        # Exact keys, never a digest or a probabilistic transposition table.
        packed = struct.pack("<B9I",*key)
        if packed in self.seen:
            self.joins+=1
            return
        self.seen.add(packed)
        if self.verbose and len(self.seen)%2000000==0:
            print("checked",len(self.seen),"elapsed",round(time.perf_counter()-self.started,2),flush=True)
        active = key[0]
        if (t%2==0)==self.lower:
            self.universal+=1
            moves = []
            for a in range(9) if active==FREE else (active,):
                mask, = struct.unpack_from("<H",self.data,self.i)
                self.i+=2
                if mask!=local(key[a+1])[0]: raise ValueError("incomplete or extra legal moves")
                moves.extend((a,b) for b in BITS[mask])
            if not moves: raise ValueError("empty universal node")
        else:
            a,b = divmod(self.data[self.i],9)
            self.i+=1
            if a>=9 or active not in (FREE,a): raise ValueError("illegal active field")
            moves = ((a,b),)
        self.edges+=len(moves)
        inv = INV[p]
        for a,b in moves:
            f,j = inv[a],inv[b]
            nxt, dest, won = play(board,f,j,1+t%2)
            updated = costs[:f]+(local(nxt[f])[1],)+costs[f+1:]
            self.visit(nxt,dest,t+1,won,updated)

    def check(self):
        try:
            self.visit((0,)*9,FREE,0,0,(3,)*9)
        except (IndexError,struct.error) as e:
            raise ValueError("truncated proof") from e
        if self.i!=len(self.data): raise ValueError("unused bytes")
        if self.edges+1!=len(self.seen)+self.joins+sum(self.leaves):
            raise ValueError("inconsistent traversal")
        return dict(expanded=len(self.seen),universal=self.universal,edges=self.edges,
                    leaves=sum(self.leaves),joins=self.joins,
                    leaf_turns={t:n for t,n in enumerate(self.leaves) if n})

def read(path):
    raw = Path(path).read_bytes()
    return gzip.decompress(raw) if raw[:2]==b'\x1f\x8b' else raw

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("kind",choices=['L','U'])
    ap.add_argument("target",type=int)
    args=ap.parse_args()
    print("file sha256",hashlib.sha256(Path(args.file).read_bytes()).hexdigest())
    proof=Proof(read(args.file),args.kind,args.target,True)
    try:
        print(proof.check())
    except ValueError as e:
        raise SystemExit(f"REJECT at byte {proof.i}: {e}")
    print("ACCEPT",args.kind,args.target,"seconds",round(time.perf_counter()-proof.started,3))

"""Independent finite tests for the line-system theorem in paper/triples.tex.

Run without arguments for the combinatorial checks alone. Add --all to
compile the strategy replay and check every opponent choice on four boards.
"""
import argparse
from itertools import combinations, product
from pathlib import Path
import subprocess


def require(x, msg):
    if not x:
        raise ValueError(msg)


def binary(k):
    n = (1 << k)-1
    return n, [(i,j,l) for i,j,l in combinations(range(n),3) if (i+1)^(j+1) == l+1]


def ternary(k):
    points = list(product(range(3), repeat=k))
    lines = [ijk for ijk in combinations(range(len(points)),3)
             if all(sum(points[i][p] for i in ijk)%3 == 0 for p in range(k))]
    return len(points), lines


def ordinary():
    return 9, [(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6)]


def asymmetric():
    # A single universal point. The maximum through the prescribed
    # third point is six. No choice of b gives size six at every i.
    return 9, [(0,1,2),(0,3,4),(0,5,6),(0,7,8),(1,3,5),(1,4,6),(2,3,7),(2,6,8)]


def completions(n, lines):
    dest = [dict() for i in range(n)]
    for L in lines:
        require(len(set(L)) == len(L) == 3 and max(L)<n and min(L)>=0,
                'not a triple')
        for x,y in combinations(L,2):
            require(y not in dest[x], 'repeated pair')
            z, = set(L)-{x,y}
            dest[x][y] = dest[y][x] = z
    return dest


def maxima(n, lines):
    """Enumerate independent sets by adding points in increasing order.
    A candidate fails exactly when it completes a previously selected pair.
    Keep all sets of greatest size.
    """
    dest = completions(n, lines)
    best = 0
    sets = []

    def visit(chosen, allowed):
        nonlocal best, sets
        s = len(chosen)
        if s>best:
            best, sets = s, []
        if s==best:
            sets.append(frozenset(chosen))
        while s+allowed.bit_count()>=best and allowed:
            bit = allowed & -allowed
            v = bit.bit_length()-1
            allowed ^= bit
            more = allowed
            for i in chosen:
                k=dest[i].get(v)
                if k is not None:
                    more &= ~(1 << k)
            if s+1+more.bit_count()>=best:
                visit(chosen+(v,), more)

    visit((), (1 << n)-1)
    return best, sets


def designs():
    # Check every ordered removed pair from maximum caps, with one
    # deletion when the cap attains the equality case of the pairing bound.
    for name, (n, L), expected in [('Fano',binary(3),4),('affine plane',ternary(2),4),
                                   ('PG(3,2)',binary(4),8),('AG(3,3)',ternary(3),9)]:
        B = completions(n,L)
        require(all(len(row)==n-1 for row in B), 'incomplete design')
        alpha, A = maxima(n,L)
        require(alpha==expected and len(A)==len(set(A)), 'maximum cap')
        h = min(alpha,(n-1)//2)
        V = set(range(n))
        pairs = 0
        for a in V:
            for b in V-{a}:
                Z = V-{a,b}
                d = B[a][b]
                require(any(set(e)<=Z for e in L), 'missing external line')
                covered = set()
                for S in A:
                    T=S&Z
                    require(d not in T or len(T)<=h, 'upper witness')
                    if len(T)>=h:
                        covered.update(T)
                    if covered==Z and alpha==h:
                        break
                require(covered==Z, 'missing lower witness')
                pairs+=1
        print(name,'n',n,'lines',len(L),'alpha',alpha,'maximum sets',len(A),
              'ordered pairs',pairs,'h',h,'time',4*n-3+2*h,flush=True)


def check_game(n,L,record):
    """Replay one sample with literal sets for marks and permanent owners."""
    V=set(range(n))
    patterns=list(map(set,L))
    occupied=[set() for _ in V]
    fields=[[set(),set()] for _ in V]
    owners=[set(),set()]
    active=None
    for t, token in enumerate(record):
        p=t%2
        i,j=map(int,token)
        require(i in V and j in V and j not in occupied[i] and
                active in (None,i), 'illegal move')
        occupied[i].add(j)
        fields[i][p].add(j)
        if i not in owners[1-p] and any(l <= fields[i][p] for l in patterns):
            owners[p].add(i)
        active=j if occupied[j]!=V else None
        if any(l <= owners[p] for l in patterns):
            require(t==len(record)-1 and p==0, 'wrong terminal')
            return
    raise ValueError('unfinished game')


def run_replays(exe):
    for name,(n,L),h in [('Fano',binary(3),3), ('affine plane',ternary(2),4),
                         ('ordinary',ordinary(),5),('asymmetric',asymmetric(),6)]:
        total = 4*n-3+2*h
        print(name,'n',n,'h',h,flush=True)

        def invoke(bound, lines, *args):
            masks = [sum(1 << i for i in l) for l in lines]
            data = ' '.join(map(str,[n,bound,len(lines),*masks]))+'\n'
            return subprocess.run([exe,*args],input=data,text=True,capture_output=True)

        def reject(r, why):
            require(r.returncode==2 and r.stderr.startswith('REJECT '+why),
                    'failed rejection '+why+': '+r.stderr[:100])
            print('REJECT',why,flush=True)

        reject(invoke(h,L,'early'), 'unmet deadline')
        reject(invoke(h-1,L), 'missing attack witness')
        if h<n-3:
            reject(invoke(h+1,L), 'missing defensive witness')
        reject(invoke(h,[*L[:-1],L[0]]), 'repeated pair')
        r=invoke(h,L)
        print(r.stdout.strip(),flush=True)
        require(r.returncode==0 and r.stdout.splitlines()[-1]=='ACCEPT '+str(total),
                'traversal failure '+r.stderr[:400])
        records = [t.split()[1:] for t in r.stdout.splitlines() if t.startswith('meet ')]
        expected = {str(i)*2 for i in range(n)}
        if name=='ordinary':
            expected={'44'}
        if name=='asymmetric':
            expected={'00'}
        require(len(records)==len(expected) and {s[0] for s in records}==expected,
                'sample roots')
        for record in records:
            require(len(record)==total, 'sample length')
            check_game(n,L,record)
        try:
            check_game(n,L,records[0][:-1])
        except ValueError as e:
            if str(e)!='unfinished game':
                raise
            print('REJECT shortened game')
        else:
            raise ValueError('bad sample accepted')
        print('PASS',name,'literal games',len(records),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--all',action='store_true')
    ap.add_argument('--exe')
    options=ap.parse_args()
    designs()
    if options.all:
        from reproduce import compile_one
        Path('tmp').mkdir(exist_ok=True)
        run_replays(options.exe or compile_one('triples'))

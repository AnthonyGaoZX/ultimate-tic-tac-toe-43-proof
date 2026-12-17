"""Exact finite-set checks for the general theorem in paper/triples.tex.

With no arguments, run the test suite. With a JSON file containing
{"n": 9, "lines": [[0,1,2], ...]}, compute the winning time and all
optimal openings when the hypotheses hold. No game tree is used here.

If each remaining point occurs at most twice, use Edmonds' algorithm.
Each computed maximum matching includes an upper-bound witness.
Use an exact deletion search for the other cases.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

from matching import maximum


def require(test, message):
    if not test:
        raise ValueError(message)


def check(n, lines):
    require(type(n) is int and n >= 7, 'order')
    near = [dict() for _ in range(n)]
    for row in lines:
        require(len(row) == 3 and all(type(x) is int and 0 <= x < n for x in row)
                and len(set(row)) == 3, 'malformed line')
        for i,j in combinations(row, 2):
            require(i not in near[j], 'repeated pair')
            k, = set(row)-{i,j}
            near[i][j] = near[j][i] = k
    return {i:r for i,r in enumerate(near) if len(r)==n-1}


def minimum_deletions(edges):
    """Branch on the deleted point meeting one still-uncovered line."""
    masks = [sum(1 << i for i,R in enumerate(edges) if x in R)
             for x in set().union(*edges)]
    options = [[mask for mask in masks if mask >> i & 1] for i in range(len(edges))]

    @lru_cache(None)
    def score(s):
        if not s:
            return 0
        i = (s & -s).bit_length()-1
        return 1+min(score(s & ~q) for q in options[i])

    result = score((1 << len(edges))-1)
    score.cache_clear()
    return result


def by_matching(edges):
    """Build the line-intersection graph using only deletable points.
    A matching covers two lines per chosen shared point. Remaining
    lines each cost one further deletion.
    """
    graph = [set() for _ in edges]
    hits = {}
    for i,R in enumerate(edges):
        require(len(R)>0, 'no permissible deletion')
        for x in R:
            prior = hits.setdefault(x, [])
            if prior:
                require(len(prior)==1, 'third incidence')
                j, = prior
                graph[j].add(i)
                graph[i].add(j)
            prior.append(i)
    matching,_ = maximum(graph)
    selected = {min(edges[i]&edges[j]) for i,j in matching}
    for R in edges:
        if not selected & R:
            selected.add(min(R))
    require(len(selected)==len(edges)-len(matching), 'deletion count')
    require(all(selected & R for R in edges), 'missed line')
    return len(selected)


def solve(n, rows, *, compare=False):
    universal = check(n,rows)
    lines = tuple(map(frozenset, rows))
    require(universal, 'no universal point')
    beta = {}
    nmatch = 0
    for a,partners in universal.items():
        residual = [L for L in lines if a not in L]
        # A two-point transversal must contain a, since its spokes
        # are otherwise disjoint. Test all choices of its partner.
        h = 0
        for b,d in partners.items():
            edges = [L-{d} for L in residual if b not in L]
            require(edges, 'two-point cover')
            small = max(Counter(x for l in edges for x in l).values()) <= 2
            if small:
                cost = by_matching(edges)
                nmatch += 1
                if compare:
                    require(cost==minimum_deletions(edges), 'matching discrepancy')
            else:
                cost = minimum_deletions(edges)
            h = max(h,n-2-cost)
        beta[a] = h
    best = min(beta.values())
    return {'time':4*n-3+2*best, 'optimal':[[a,a] for a in beta if beta[a]==best],
            'beta':beta, 'matchings':nmatch}


def direct(n, rows):
    """Use a truth table of subsets. Test splitting and independence
    on the whole system, without a point-deletion solver.
    """
    universal = check(n,rows)
    masks = [sum(1<<x for x in l) for l in rows]
    free = [s for s in range(1<<n) if not any((s&l)==l for l in masks)]
    alpha = max(map(int.bit_count,free))
    if alpha>n-3:
        return alpha,{}
    beta = {}
    for a,p in universal.items():
        pairs = [(1<<b)+(1<<d) for b,d in p.items() if b<d]
        beta[a] = max(s.bit_count() for s in free if not (s & (1<<a)) and
                      any((s&r).bit_count()==1 for r in pairs))
        via_maximum = any((s.bit_count()==alpha and not (s & (1<<a))
                          and any((s&r).bit_count()==1 for r in pairs)) for s in free)
        require(beta[a]==alpha-(not via_maximum), 'two possible indices')
    return alpha,beta


def systems(n):
    """All labelled systems with the lines through point zero fixed.
    Each additional triple takes at most one point from each pair.
    """
    hub = [(0,i,i+1) for i in range(1,n,2)]
    more = [t for t in combinations(range(1,n),3) if len({(x-1)//2 for x in t})==3]

    def go(rows, remaining):
        yield rows
        for i,x in enumerate(remaining):
            yield from go(rows+[x],
                          [t for t in remaining[i+1:] if len(set(t)&set(x))<=1])
    yield from go(hub,more)


def sweep(n, expected):
    count = covered = matchings = 0
    times = Counter()
    for L in systems(n):
        count += 1
        alpha, beta = direct(n,L)
        if not beta:
            covered += 1
            try:
                solve(n,L)
            except ValueError as exc:
                require(str(exc)=='two-point cover', 'cover test')
            else:
                raise ValueError('missed two-point cover')
            continue
        result = solve(n,L,compare=True)
        require(result['beta']==beta, 'wrong rooted size')
        t = result['time']
        require(t in (4*n-3+2*alpha,4*n-5+2*alpha), 'winning time')
        times[t] += 1
        matchings += result['matchings']
    require((count,count-covered)==expected, 'number of systems')
    print('order',n,'labelled',count,'no two-point cover',count-covered,
          'matching checks',matchings,'times',dict(sorted(times.items())),flush=True)


def unequal():
    # The points 5,...,12 stand for the eight binary triples x=0,...,7.
    rows = [(0,1,2),(0,3,4),(1,3,5),(1,4,8)]
    for i,j,omit in [(0,1,None),(1,3,0),(2,2,None),(3,4,0),(4,5,3)]:
        for x in range(8):
            y = x^j
            if x<y and omit not in (x,y):
                rows.append((i,5+x,5+y))
    return 13,rows


def example_checks():
    from designs import ordinary, binary, ternary, asymmetric
    for name, data, time in [('ordinary',ordinary(),43), ('Fano',binary(3),31),
                             ('affine',ternary(2),41), ('uneven',asymmetric(),45),
                             ('unequal',unequal(),63)]:
        alpha,beta = direct(*data)
        record = solve(*data,compare=True)
        require(record['beta']==beta and record['time']==time, 'example check')
        if name=='unequal':
            require(beta=={0:7,1:8} and record['optimal']==[[0,0]], 'unequal openings')
        if name=='uneven':
            n,L = data
            for b in range(1,n):
                Z = set(range(n))-{0,b}
                # No b gives size six through every possible starting point.
                usable = set().union(*(set(T) for T in combinations(Z,6)
                                       if not any(set(l)<=set(T) for l in L)))
                require(usable!=Z, 'unnecessary stronger hypothesis')
        print(name,'alpha',alpha,record,flush=True)


def cover_test():
    count = matches = 0
    # All labelled subcubic graphs on 2 through 5 vertices, each
    # padded by a disjoint triangle as in the hardness reduction.
    for size in range(2,6):
        possible = list(combinations(range(size),2))
        for mask in range(1<<len(possible)):
            E = [p for i,p in enumerate(possible) if mask >> i & 1]
            if any(sum(x in p for p in E)>3 for x in range(size)):
                continue
            count += 1
            tau = min(c.bit_count() for c in range(1<<size)
                      if all(c & ((1<<v)|(1<<w)) for v,w in E))
            E += list(combinations(range(size,size+3),2))
            q = size+3+len(E)
            n = 2*q+1
            a = 2*q
            L = [(a,j,j+q) for j in range(q)]
            L.extend((v,w,i) for i,(v,w) in enumerate(E,size+3))
            degree = Counter(x for l in L for x in l)
            require(max(degree[x] for x in range(a))<=4, 'degree')
            result = solve(n,L,compare=True)
            matches += result['matchings']
            require(result['optimal']==[[a,a]] and len(result['beta'])==1,
                    'unique opening')
            require(result['time']==6*n-5-2*(tau+2), 'cover reduction')
    print('subcubic graphs',count,'matching checks',matches,flush=True)


def negative():
    def reject(fn,why):
        try:
            fn()
        except ValueError as e:
            require(str(e)==why, 'wrong rejection '+str(e))
            print('REJECT',why)
        else:
            raise ValueError('accepted '+why)
    reject(lambda: by_matching([{0,1},{0,2},{0,3}]),'third incidence')
    reject(lambda: solve(7,[(0,1,2),(0,1,3)]),'repeated pair')
    reject(lambda: solve(7,[(0,1,2),(0,3,4),(0,5,6)]),'two-point cover')
    reject(lambda: solve(7,[(0,1,2)]),'no universal point')
    reject(lambda: require(solve(*unequal())['optimal']==[[0,0],[1,1]],
                           'false optimal move'), 'false optimal move')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance',nargs='?',type=Path)
    args = parser.parse_args()
    if args.instance:
        data = json.loads(args.instance.read_text('utf8'))
        print(json.dumps(solve(data['n'],data['lines']),indent=2))
    else:
        negative()
        example_checks()
        sweep(7,(35,14))
        sweep(9,(8177,7840))
        cover_test()
        print('PASS finite-set checks')

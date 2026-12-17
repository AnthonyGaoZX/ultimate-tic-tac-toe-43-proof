"""Construct full Steiner triple systems from subcubic graphs (Section 9).

No arguments runs the checks. Otherwise give a JSON graph with keys
"n" and "edges", for instance {"n":3,"edges":[[0,1],[1,2]]}. We append
a disjoint triangle, so the parameter t in the formula is the minimum
cover size of the input graph PLUS TWO. The construction need not know
this number. Use --write FILE to save the system, one JSON object with
keys n and lines. Points 0,...,q-1 are lower copies, q,...,2q-1 upper
copies and 2q denotes infinity. The doubles in queries are indexed
by original vertices and are tested in Theorem 14.
"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

from systems import minimum_deletions, require


def graph(n, rows):
    require(type(n) is int and n >= 1, 'vertex count')
    degree = [0]*n
    E = set()
    for edge in rows:
        require(isinstance(edge,(list,tuple)) and len(edge)==2
                and all(type(i) is int and 0 <= i < n for i in edge), 'edge')
        v,w = sorted(edge)
        require(v != w and (v,w) not in E, 'not simple')
        E.add((v,w))
        degree[v] += 1
        degree[w] += 1
    require(max(degree) <= 3, 'not subcubic')
    return n+3, sorted(E)+list(combinations(range(n,n+3),2))


def third(x,y):
    """Coordinatewise -x-y in base three."""
    total,place = 0,1
    while x or y:
        total += place*((-x-y)%3)
        place *= 3
        x //= 3
        y //= 3
    return total


def labels(n,E):
    """Label vertices in order, filling in the edges as we go."""
    s = n+len(E)
    q = 9
    while q < 16*(s+1):
        q *= 3
    earlier = [[] for _ in range(n)]
    for i,j in E:
        earlier[j].append(i)
    used = set()
    f = []
    for v in range(n):
        for z in range(q):
            if z in used:
                continue
            new = [third(z,f[i]) for i in earlier[v]]
            if not used.isdisjoint(new):
                continue
            f.append(z)
            used.update([z,*new])
            break
        else:
            raise ValueError('no label')
    return q, f


def mask(q,f,E):
    """Check injectivity and compute the switched base lines."""
    require(all(type(x) is int and 0 <= x < q for x in f), 'label range')
    tags = [third(f[i],f[j]) for i,j in E]
    s = len(f)+len(E)
    require(len(set(f+tags))==s, 'label collision')
    require(16*(s+1) <= q < 48*(s+1), 'order bound')
    return {tuple(sorted((f[i],f[j],z))) for (i,j),z in zip(E,tags)}


@lru_cache(maxsize=3)
def base(q):
    r = q
    while r > 1 and r%3==0:
        r //= 3
    require(r==1 and q>=9, 'affine order')
    lines = []
    for a,b in combinations(range(q),2):
        c = third(a,b)
        if b < c:
            lines.append((a,b,c))
    require(len(lines)*6==q*(q-1), 'base line count')
    return lines


def lift(q,H):
    for i in range(q):
        yield i,i+q,2*q
    for a,b,c in base(q):
        lo,hi = (c+q,c) if (a,b,c) in H else (c,c+q)
        yield a,b,lo
        yield a,b+q,hi
        yield a+q,b,hi
        yield a+q,b+q,lo


@lru_cache(maxsize=3)
def affine_lines(q):
    return frozenset(base(q))


def verify(q,H,rows):
    """Check every pair, each lifted parity and all selected lines.

    With 2q+1 points, an unordered pair can be checked once in its
    smaller endpoint's byte array. The count test then gives coverage.
    Independent of the label assignment and of how lift orders its bits.
    """
    n = 2*q+1
    seen = [bytearray(n) for _ in range(n)]
    legal = affine_lines(q)
    high = set()
    count = 0
    for x,y,z in rows:
        i,j,k = sorted((x,y,z))
        if not 0 <= i < j < k < n:
            raise ValueError('triple')
        if seen[i][j] or seen[i][k] or seen[j][k]:
            raise ValueError('pair collision')
        seen[i][j] = seen[i][k] = seen[j][k] = 1
        count += 1
        if k==2*q:
            require(j==i+q, 'fibre')
        else:
            a,b,c = x%q,y%q,z%q
            require((a,b,c) in legal, 'non-affine line')
            require((x//q ^ y//q ^ z//q)==((a,b,c) in H), 'parity')
            if i>=q:
                high.add((a,b,c))
    require(6*count==n*(n-1), 'missing line')
    require(high==H, 'upper lines')
    return count


def check_base(q):
    """Test the affine relation directly without calling third."""
    for a,b,c in base(q):
        while c:
            require((a%3+b%3+c%3)%3==0, 'base coordinates')
            a,b,c = a//3,b//3,c//3
    print('affine order',q,'lines',len(base(q)),flush=True)


def single():
    q = 27
    check_base(q)
    H = {(0,1,2)}
    rows = list(lift(q,H))
    count = verify(q,H,rows)
    rim = set(range(q,2*q+1))
    best = [rim-{i} for i in rim if all(not set(row) <= rim-{i} for row in rows)]
    # Section 7 excludes a maximum set with a lower point. Every
    # remaining set of size q is obtained by the single omission above.
    require(len(best)==3,'maximum sets')
    times = {}
    for a in range(2*q+1):
        splits = any(a not in S and any(a in r and len(S.intersection(r))==1
                                         for r in rows) for S in best)
        times[a] = 4*(2*q+1)-3+2*(q-1+int(splits))
    require({a for a in times if times[a]==269}==rim-{27,28,29}, 'fast doubles')
    require(list(times.values()).count(271)==30,'slow doubles')
    print('order 55 lines',count,'maximum sets in upper part',len(best),
          '25 doubles at 269, 30 at 271')


def all_supports(U,edges,t):
    """Union of all covers of size t by direct enumeration."""
    possible = set()
    for points in combinations(U,t):
        c = set(points)
        if all(not c.isdisjoint(e) for e in edges):
            possible.update(c)
    require(bool(possible), 'no minimum cover')
    return possible


def choices(m,F,f,H,t):
    """Compare all queried vertices, independently of the labelling order.

    On the high side, maximum independent sets within R are exactly the
    complements of minimum covers of H. No unused label can be in a
    minimum cover. A missing high point splits its infinity/low pair.
    """
    U = set().union(*H)
    require(all(sum(x in row for row in H)<=3 for x in U), 'local changes')
    verts = all_supports(range(m),F,t)
    tags = all_supports(U,H,t)
    fast = {i for i in range(m) if f[i] not in tags}
    require(fast==set(range(m))-verts, 'queried double')
    return fast


def graph_tests():
    graphs = lines = ties = slower = 0
    orders = set()
    for n in range(2,6):
        edges = list(combinations(range(n),2))
        for bits in range(1 << len(edges)):
            E = [e for j,e in enumerate(edges) if bits >> j & 1]
            if any(sum(i in e for e in E)>3 for i in range(n)):
                continue
            tau = min(b.bit_count() for b in range(1<<n)
                      if all((b >> i | b >> j) & 1 for i,j in E))
            m,F = graph(n,E)
            q,f = labels(m,F)
            if q not in orders:
                check_base(q)
                orders.add(q)
            H = mask(q,f,F)
            require(len(H)==len(F), 'edge count')
            t = minimum_deletions(H)
            require(t==tau+2,'transversal')
            # The inequality used to exclude all lower points even
            # with the weakest possible bound t <= s.
            s = m+len(F)
            require(5*q+9+9*s < 6*(q+1-s), 'separation')
            lines += verify(q,H,lift(q,H))
            fast = choices(m,F,f,H,t)
            ties += len(fast)
            slower += m-len(fast)
            graphs += 1
        print('through',n,'vertices',graphs,'graphs',lines,'lifted lines',flush=True)
    require(graphs==842,'graph count')
    print('vertex queries',ties+slower,'tied',ties,'two-ply delay',slower)
    require(ties and slower,'both outcomes')


def negative():
    def reject(thunk,why):
        try:
            thunk()
        except ValueError as e:
            require(str(e)==why,'unexpected error '+str(e))
            print('REJECT',why)
        else:
            raise ValueError('accepted '+why)
    reject(lambda:graph(3,[(0,1),(1,0)]),'not simple')
    reject(lambda:graph(5,[(0,i) for i in range(1,5)]),'not subcubic')
    reject(lambda:mask(81,[0,1,2],[(0,1)]),'label collision')
    H = {(0,1,2)}
    cases = list(lift(27,H))
    reject(lambda:verify(27,H,cases[:-1]),'missing line')
    reject(lambda:verify(27,H,cases+[cases[0]]),'pair collision')
    reject(lambda:verify(27,H,[(0,1,3)]),'non-affine line')
    # Still an STS after switching one line back. Pair checks alone
    # cannot detect the wrong graph.
    reject(lambda:verify(27,H,lift(27,set())),'parity')
    # Swapping an endpoint with the middle of a path changes membership.
    m,E = graph(3,[(0,1),(1,2)])
    q,f = labels(m,E)
    lines = mask(q,f,E)
    require(choices(m,E,f,lines,3)=={0,2}, 'path example')
    f[0],f[1] = f[1],f[0]
    reject(lambda:choices(m,E,f,lines,3),'queried double')


def construct(file,out):
    data = json.loads(file.read_text('utf8'))
    n,E = graph(data['n'],data['edges'])
    q,f = labels(n,E)
    H = mask(q,f,E)
    count = verify(q,H,lift(q,H))
    print(json.dumps(dict(q=q, n=2*q+1, triples=count, vertices=f, switched=sorted(H),
                          optimal=[2*q,2*q], queries=[[q+x,q+x] for x in f[:-3]],
                          time=f'{10*q-3} - 2*tau(input)')))
    if out:
        with out.open('x',encoding='utf8',newline='\n') as stream:
            stream.write('{"n":%d,"lines":[\n' % (2*q+1))
            for j,row in enumerate(lift(q,H)):
                if j:
                    stream.write(',\n')
                stream.write(json.dumps(row))
            stream.write('\n]}\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph',nargs='?',type=Path)
    parser.add_argument('--write',type=Path)
    args = parser.parse_args()
    if args.graph:
        construct(args.graph,args.write)
    elif args.write:
        parser.error('--write requires a graph file')
    else:
        negative()
        single()
        graph_tests()
        print('PASS Steiner construction')

"""Maximum matching in a finite undirected simple graph.

Each call returns a matching and a set of vertices giving the same upper
bound on its size. The small verifier uses only adjacency and connected
components. It needs no information about how a matching was found.
"""
from collections import deque
from itertools import combinations
import random


def require(test, why):
    if not test:
        raise ValueError(why)


def validate(g):
    for i, ns in enumerate(g):
        for j in ns:
            require(type(j) is int and 0 <= j < len(g) and j != i and i in g[j],
                    'non-simple graph')


def verify(g, pairs, cut):
    """At most |cut| edges can touch the cut. Every other matched edge
    is internal to a component C of its complement, with at most floor(|C|/2)
    such edges in C. Equality certifies maximum cardinality.
    """
    validate(g)
    remaining = set(range(len(g)))
    used = set()
    for a,b in pairs:
        require(a in remaining and b in g[a], 'absent edge')
        require(a not in used and b not in used, 'reused vertex')
        used.update((a,b))
    require(len(set(cut))==len(cut) and set(cut)<=remaining, 'invalid cut')
    remaining.difference_update(cut)
    upper = len(cut)
    while remaining:
        todo = [remaining.pop()]
        size = 0
        while todo:
            u = todo.pop()
            size += 1
            for v in g[u]:
                if v in remaining:
                    remaining.remove(v)
                    todo.append(v)
        upper += size//2
    require(len(pairs)==upper, 'no matching equality')
    return upper


def maximum(g):
    """Edmonds' alternating forest with contraction of odd cycles.
    g[i] is the set of neighbours of vertex i, with vertices numbered from 0.
    """
    validate(g)
    n = len(g)
    adj = [sorted(ns) for ns in g]
    mate = [-1]*n

    def augment(x,y):
        # Trace one side of the path. Even vertices take their new
        # partners from the edge that led to the preceding odd vertex.
        while x != -1:
            old = mate[x]
            mate[x] = y
            if old == -1:
                break
            x,y = pred[old],old
            mate[y] = x

    def trunk(a,b):
        # Lowest common ancestor among contracted even vertices.
        path = set()
        while True:
            a = base[a]
            path.add(a)
            if mate[a]==-1:
                break
            a = pred[mate[a]]
        while base[b] not in path:
            b = pred[mate[base[b]]]
        return base[b]

    def link(x,y,top,cycle):
        # Record the alternate route through one arm of an odd cycle.
        # These predecessors also expand this arm during augmentation.
        while base[x] != top:
            odd = mate[x]
            cycle.update((base[x],base[odd]))
            pred[x] = y
            x,y = pred[odd],odd

    while True:
        base = list(range(n))
        pred = [-1]*n
        root = [i if mate[i]==-1 else -1 for i in range(n)]
        queue = deque(i for i in range(n) if root[i]!=-1)
        found = False
        while queue and not found:
            u = queue.popleft()
            for v in adj[u]:
                if base[u]==base[v] or mate[u]==v:
                    continue
                if root[v]==-1:
                    if pred[v]==-1:
                        pred[v] = u
                        w = mate[v]
                        root[w] = root[u]
                        queue.append(w)
                elif root[v]!=root[u]:
                    augment(u,v)
                    augment(v,u)
                    found = True
                    break
                else:
                    top = trunk(u,v)
                    cycle = set()
                    link(u,v,top,cycle)
                    link(v,u,top,cycle)
                    for i in range(n):
                        if base[i] in cycle:
                            base[i] = top
                            if root[i]==-1:
                                root[i] = root[u]
                                queue.append(i)
        if not found:
            pairs = [(i,j) for i,j in enumerate(mate) if i<j]
            cut = [i for i in range(n) if pred[i]!=-1 and root[i]==-1]
            verify(g,pairs,cut)
            return pairs,cut


def brute(g):
    """Exhaust over the possible partners of the first remaining vertex."""
    def go(left):
        if len(left)<2:
            return 0
        i = min(left)
        rest = left-{i}
        best = go(rest)
        for j in rest & g[i]:
            best = max(best,1+go(rest-{j}))
        return best
    return go(set(range(len(g))))


def make(n,edges):
    g = [set() for _ in range(n)]
    for i,j in edges:
        g[i].add(j)
        g[j].add(i)
    return g


def tests():
    def reject(g,pairs,cut,reason):
        try:
            verify(g,pairs,cut)
        except ValueError as e:
            require(str(e)==reason, 'unexpected error')
            print('REJECT',reason)
        else:
            raise ValueError('bad matching accepted')
    star = make(6, [(0,x) for x in range(1,6)])
    reject(star,[(1,2)],[0],'absent edge')
    reject(star,[(0,1),(0,2)],[0],'reused vertex')
    reject(star,[(0,1)],[6],'invalid cut')
    reject(star,[(0,1)],[],'no matching equality')
    reject([{1},set()],[],[],'non-simple graph')
    reject(make(4,[(0,1),(1,2),(2,3)]),[(1,2)],[],'no matching equality')
    count = 0
    for n in range(7):
        edges = list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            g = make(n,(e for j,e in enumerate(edges) if (mask>>j)&1))
            pairs,cut = maximum(g)
            require(verify(g,pairs,cut)==brute(g), 'brute-force disagreement')
            count += 1
    print('all labelled simple graphs on 0 to 6 vertices',count)
    rng = random.Random(43)
    for j in range(400):
        n = rng.randrange(7,12)
        p = rng.random()*0.90
        g = make(n,(e for e in combinations(range(n),2) if rng.random()<p))
        pairs,cut = maximum(g)
        require(verify(g,pairs,cut)==brute(g), 'random disagreement')
    print('random brute-force checks',400)
    for n in (31,50,71,119,150):
        for p in (1/n,2/n,4/n,7/n,.5,1):
            g = make(n,(e for e in combinations(range(n),2) if rng.random()<p))
            verify(g,*maximum(g))
    print('certified graphs through 150 vertices',30)
    print('PASS matching')


if __name__=='__main__':
    tests()

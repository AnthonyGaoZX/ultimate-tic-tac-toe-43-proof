"""Small independent minimax check of the directed-graph theorem.

Exhaust all directed graphs (loops permitted) on up to four vertices,
taking p=0 by relabelling. Only O's initial move is unrestricted unless
an exhausted vertex is named. The value is the number of X moves that
O can guarantee with no forbidden visit and no repeated target.
"""
from functools import lru_cache


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def exhaust(size):
    n = size
    all_vertices = (1 << n) - 1

    def row(graph, i):
        return (graph >> (n*i)) & all_vertices

    def arcs(graph, dest):
        exits = row(graph, dest) if dest is not None else 0
        return (exits << (n*dest)) if exits else graph

    @lru_cache(maxsize=300000)
    def defend(graph, dest, unused):
        best = 0
        for o in bits(arcs(graph, dest)):
            nxt = graph ^ (1 << o)
            choices = arcs(nxt, o % n)
            if not choices:
                continue
            worst = n*n+1
            for x in bits(choices):
                i, j = divmod(x, n)
                if i and not (unused >> i & 1):
                    worst = 0
                    break
                value = 1 + defend(nxt ^ (1 << x), j, unused & ~(1 << i))
                worst = min(worst, value)
                if worst <= best:
                    break
            best = max(best, worst)
        return best

    covered = cases = single = 0
    guards = {}
    for graph in range(1 << (n*n)):
        rows = [row(graph, i) for i in range(n)]
        others = rows[0] & ~1
        if not rows[0] & 1 or not others:
            continue
        paired = all(rows[q] & 1 for q in bits(others))
        seen = False
        for targets in range(0, 1 << n, 2):
            loops = all(rows[g] & (1 << g) for g in bits(targets))
            reach = all(not exits or exits & targets == targets for exits in rows[1:])
            expected = others.bit_count()+targets.bit_count()
            if paired and loops and reach:
                actual = defend(graph, None, targets)
                if actual != expected:
                    raise ValueError((n, rows, targets, actual, expected))
                seen = True
                cases += 1
                single += targets.bit_count() == 1
                continue
            # Look for a counterexample to dropping just one hypothesis.
            missing = [key for key, ok in [('reverse', paired), ('target-loop', loops),
                                           ('reach', reach)] if not ok]
            if len(missing) != 1 or missing[0] in guards:
                continue
            # Avoid trivial shortages of arcs for the first two examples.
            if missing[0] != 'target-loop' and (
                    not all(rows) or not targets or graph.bit_count() <= 2*expected):
                continue
            actual = defend(graph, None, targets)
            if actual < expected:
                guards[missing[0]] = (rows, list(bits(targets)), actual, expected)
        covered += seen
    print('n', n, 'graphs inspected', 1 << (n*n), 'qualifying', covered,
          'graph/target pairs', cases, 'singletons', single)
    for name, (rows, targets, actual, predicted) in sorted(guards.items()):
        print('counterexample without', name, 'rows', rows, 'targets', targets,
              'actual', actual, 'formula', predicted)
    if (covered, cases, single) != {2: (2, 3, 1), 3: (80, 129, 44),
                                    4: (9728, 14403, 4140)}[n]:
        raise ValueError('coverage changed')
    if n >= 3 and len(guards) != 3:
        raise ValueError('missing counterexample')
    defend.cache_clear()


if __name__ == '__main__':
    for n in range(2, 5):
        exhaust(n)
    print('PASS exact visit bound')

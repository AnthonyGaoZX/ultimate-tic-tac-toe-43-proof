"""Recount optimal histories and physical positions, using the open rules.

The optimal policy sets are hypotheses here, proved in UT3.Kernel.Optimal.book24
in the Lean development. Multiplicities count sequences of marks.
An expired destination and a free choice are identified by active_field().
"""
from collections import Counter
from rules import State, X, EMPTY, LINES, cell, has_line


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def key(s):
    return s.xm, s.om, s.owner, s.active_field()


def replies(s, b, t):
    if t == 1:
        return [cell(4, 4)]
    f = s.active_field()
    if t < 17:
        return [cell(f, 4)]
    if t == 17:
        return [cell(b, b)]
    d = 8-b
    if s.owner[d] == X:
        require(t == 23 and f not in (None, b, d, 4), 'unexpected choice')
        return [cell(f, b), cell(f, d)]
    if f is None:
        f = d
    return [cell(f, b if s.at(f, b) == EMPTY else d)]


def sprint(s, b):
    """Test an immediate dd win of field d, followed by returns to d."""
    d = 8-b
    dd = cell(d, d)
    if s.owner[d] != EMPTY or dd not in s.legal_moves():
        return False
    nxt = s.play(dd)
    if nxt.owner[d] != X or nxt.active_field() != d:
        return False
    available = {d}
    for mv in nxt.legal_moves():
        i = mv % 9
        if (nxt.owner[i] == EMPTY and nxt.at(i, d) == EMPTY and
                has_line(nxt.xm[i] | (1 << d))):
            available.add(i)
    return any(set(line) <= available for line in LINES)


def tally(policy=replies, early=sprint, report=True):
    init = State.initial('open')
    layer = {key(init): [init, None, 1]}
    dropped = Counter()
    forks = Counter()
    for t in range(1, 25):
        step = {}
        for pos, (s, b, w) in layer.items():
            legal = s.legal_moves()
            options = policy(s, b, t) if t % 2 else legal
            require(options and len(options) == len(set(options)), ('options', t))
            if t % 2 and len(options) > 1:
                require(t == 23 and len(options) == 2, ('extra', t))
                forks[pos] += w
            retained = 0
            for mv in options:
                v = s.play(mv)
                require(not v.is_over(), ('terminal', t))
                dest = mv % 9 if t == 16 else b
                if t == 24 and early(v, dest):
                    dropped[key(v)] += w
                    continue
                retained += 1
                rec = step.setdefault(key(v), [v, dest, 0])
                require(dest == rec[1], ('ambiguous last exit', t))
                rec[2] += w
            require(retained > 0, ('cannot preserve horizon', t))
        layer = step
        total = sum(entry[-1] for entry in step.values())
        if report:
            print(t, 'boards', len(step), 'ordered', total)
        if t in (17, 21, 22, 23, 24):
            expected = {17: (8, 40320), 21: (224, 40320*56),
                        22: (1344, 40320*336), 23: (544, 40320*348),
                        24: (2744, 70882560)}
            require((len(step), total) == expected[t], ('layer', t, len(step), total))
    require(not set(layer).intersection(dropped), 'inconsistent classification')
    require((len(forks), forks.total()) == (48, 483840), 'number of choices')
    require((len(dropped), dropped.total()) == (24, 725760), 'number of sprints')
    counts = Counter()
    for s, b, w in layer.values():
        counts[b] += w
    for b in range(9):
        expect = 0 if b == 4 else (1752 if b % 2 == 0 else 1764)*5040
        require(counts[b] == expect, ('last exit', b))
    if report:
        print('forks', len(forks), forks.total())
        print('shortened', len(dropped), dropped.total())
        print('retained per b', sorted(counts.items()))
        print('before excluding shortened', total+dropped.total())


def main():
    tally()
    for label, f, g in [
        ('disallow second optimal reply', lambda s,b,t: replies(s,b,t)[:1], sprint),
        ('ignore all sprints', replies, lambda s,b: False),
        ('admit duplicate move', lambda s,b,t: replies(s,b,t)*2, sprint),
    ]:
        try:
            tally(f, g, False)
        except ValueError as err:
            print('REJECT', label, err)
        else:
            raise ValueError('bad policy was accepted')
    print('OK ordered histories and three negative controls')


if __name__ == '__main__':
    main()

"""An executable version of the defence in PROOF.md.

Compare the reference policy with src/short.cpp on sample games. With --all,
also check every X continuation to its deadline in C++ without cost bounds.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from random import Random
import subprocess
from rules import State, cell, coords, LINES, O, X

ALL = frozenset(range(9))


@dataclass(frozen=True)
class Plan:
    phase: str = 'begin'
    a: int = -1
    b: int = -1
    c: int = -1
    k: int = -1
    targets: frozenset = frozenset()


def reply(s, plan):
    """Input an open position just after X moves. Return the O move and memory."""
    i, j = coords(s.last)
    f = s.active_field()
    phase = plan.phase
    a, b, c, k, G = plan.a, plan.b, plan.c, plan.k, plan.targets

    def exits(p):
        return frozenset(q for q in ALL if not s.at(p, q))

    if phase == 'begin':
        a = i
        if i == j:
            phase = 'row'
        else:
            b, phase = j, 'pair'
    if phase == 'row':
        if j == a:
            usable = exits(a)
            if not usable:
                return cell(i, i), Plan('hold', a, i, targets=ALL-{a, i})
            r = 0 if a == 4 else min(
                p for p in ALL-{a} if not any({a, p} <= set(l) for l in LINES))
            row = next(set(l) for l in LINES[:3] if not {a, r}.intersection(l))
            q = min((usable & row) or (usable-{r}) or {r})
            return cell(a, q), Plan('row', a)
        b = j
        phase = 'second' if s.is_full(a) and i == j else 'pair'
    Z = ALL - {a, b}
    if phase == 'pair':
        if b in exits(f):
            return cell(f, b), Plan('pair', a, b)
        if (f in Z and all(a not in exits(p) for p in Z-{f}) and
                (s.owner[a] == O or not any({a, b, f} == set(l) for l in LINES))):
            return cell(f, f), Plan('exit', a, b, f)
        return cell(f, a), (Plan('spread', a, b, targets=Z) if s.is_full(a)
                            else Plan('pair', a, b))
    if phase == 'second':
        if j == b:
            other = exits(b) & Z
            if other:
                return cell(b, min(other)), Plan('second', a, b)
            return cell(b, a), (Plan('five', a, b) if a == 4 else
                                Plan('spread', a, b, targets=Z))
        return cell(j, b if i == j else j), Plan('exit', a, b, j, i)
    if phase == 'exit':
        if f is not None:
            if f == a or (i == c and f == k):
                return cell(f, b), plan
            return cell(f, i), plan
        W = Z-{c}
        p = min(q for q in W if not any(q in l and set(l) <= {a, b, c, q} for l in LINES))
        common = (W-{p}) & exits(b) & exits(c)
        return cell(p, p), Plan('hold', a, b, targets=common)
    if phase == 'hold':
        if not s.is_full(i):
            return cell(f, i), plan
        phase = 'spread'
    if phase == 'spread':
        G = G-{i}
        mem = Plan('spread', a, b, targets=G)
        if f is None:
            return cell(min(G), min(G)), mem
        if f in G:
            return cell(f, f), mem
        if G & exits(f):
            return cell(f, min(G & exits(f))), mem
        if f == b and len(exits(b)) == 1:
            return cell(b, min(exits(b))), mem
        raise ValueError('out of fresh destinations')
    if phase == 'five':
        T = G or Z-{5 if i == 2 else 2, 7 if i == 6 else 6}
        return cell(f, min(T & exits(f))), Plan('five', a, b, targets=T)
    raise ValueError(phase)


def example():
    s, p, history = State.initial(), Plan(), []
    b = d = None
    while not s.is_over() and s.turn < 43:
        f = s.active_field()
        if s.turn == 0:
            m = cell(4, 4)
        elif s.turn == 41:
            m = s.legal_moves()[0]  # lower bound already established
        elif s.to_move == O:
            m, p = reply(s, p)
        elif s.turn < 16:
            m = cell(f, 4)
        elif s.turn == 16:
            b, d = f, 8-f
            m = cell(b, b)
        else:
            q = d if f is None else f
            m = cell(q, b if s.at(q, b) == 0 else d)
        s = s.play(m)
        history.append('%d%d' % coords(m))
    if s.turn != 43 or s.winner != X:
        raise ValueError(history)
    print('X wins at 43', ' '.join(history))


def compare(exe):
    rng = Random(172026)
    tests, counts = [], Counter()
    for first in range(81):
        limit = 41 if first == 40 else 43
        for budget in range(17 if first % 10 == 0 else 1):
            for _ in range(20):
                s, p, g = State.initial(), Plan(), []
                while s.turn < limit-1 and not s.winner:
                    f = s.active_field()
                    if not g:
                        m = first
                    elif s.turn <= 2*budget and p.phase == 'row':
                        m = cell(f, f if s.is_full(p.a) else p.a)
                    elif s.turn <= 2*budget and p.phase == 'second':
                        m = cell(f, p.b)
                    else:
                        m = rng.choice(s.legal_moves())
                    g.append(m)
                    s = s.play(m)
                    if s.winner:
                        raise ValueError(('early win', g))
                    o, p = reply(s, p)
                    counts[p.phase] += 1
                    g.append(o)
                    s = s.play(o)
                tests.append(g)
    text = ''.join(' '.join(map(str, g[::2]))+'\n' for g in tests)
    r = subprocess.run([exe, 'oracle'], text=True, input=text, check=True, capture_output=True)
    if len(r.stdout.splitlines()) != len(tests):
        raise ValueError('length')
    for g, line in zip(tests, r.stdout.splitlines()):
        if list(map(int, line.split())) != g[1::2]:
            raise ValueError((g, line))
    print('PASS independent reference games', len(tests), 'O replies', sum(counts.values()), counts)
    for args, reason in [(['wrong'], 'illegal first response'), (['invalid'], 'missing root')]:
        bad = subprocess.run([exe, *args], text=True, capture_output=True)
        if bad.returncode != 2 or 'REJECT '+reason not in bad.stderr:
            raise ValueError(('failure to reject', args))
        print(bad.stderr.strip())
    bad = subprocess.run([exe, 'oracle'], input='40 40\n', text=True, capture_output=True)
    if bad.returncode != 2 or 'REJECT bad sample' not in bad.stderr:
        raise ValueError('corrupt sample not rejected')
    print(bad.stderr.strip())


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--exe')
    args = parser.parse_args()
    example()
    if args.test or args.all:
        from reproduce import compile_one, run
        Path('tmp').mkdir(exist_ok=True)
        exe = args.exe or compile_one('short')
        compare(exe)
        if args.all:
            run(exe, 'all')

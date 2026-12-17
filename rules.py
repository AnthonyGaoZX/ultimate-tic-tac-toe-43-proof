"""Reference rules for the open game. Both board indices run from 0 to 8."""
from dataclasses import dataclass
from functools import lru_cache

EMPTY, X, O = 0, 1, 2
INDICES = range(9)
FULL = (1 << 9) - 1
LINES = tuple(tuple(3*r+c for c in range(3)) for r in range(3))
LINES += tuple(tuple(3*r+c for r in range(3)) for c in range(3))
LINES += ((0, 4, 8), (2, 4, 6))


LINE_MASKS = tuple(sum(1 << j for j in ln) for ln in LINES)


def replay(moves):
    s = State.initial()
    for m in moves:
        s = s.play(m)
    return s


def cell(i, j):
    return 9*i+j


def coords(m):
    return divmod(m, 9)


def transform_cell(p, m):
    i, j = coords(m)
    return cell(p[i], p[j])


def symmetries():
    """Start with the identity. Rotate a quarter turn between pairs."""
    p = tuple(INDICES)
    for _ in range(4):
        yield p
        yield tuple(i//3*3 + 2-i%3 for i in p)
        p = tuple((i%3)*3 + 2-i//3 for i in p)


SYMMETRIES = tuple(symmetries())


@lru_cache(maxsize=512)
def has_line(mask):
    return any(all(mask & (1 << j) for j in ln) for ln in LINES)


def replace(values, i, value):
    return values[:i] + (value,) + values[i+1:]


@dataclass(frozen=True)
class State:
    xm: tuple = (0,)*9
    om: tuple = (0,)*9
    owner: tuple = (0,)*9
    turn: int = 0
    last: int | None = None
    winner: int = EMPTY

    @classmethod
    def initial(cls, variant='open'):
        if variant != 'open':
            raise ValueError('only the open rules are defined')
        return cls()

    def at(self, i, j):
        if self.xm[i] & (1 << j):
            return X
        if self.om[i] & (1 << j):
            return O
        return EMPTY

    @property
    def to_move(self):
        return X if self.turn % 2 == 0 else O

    def is_full(self, i):
        return self.xm[i] | self.om[i] == FULL

    def active_field(self):
        if self.last is None or self.is_full(self.last % 9):
            return None
        return self.last % 9

    def is_over(self):
        return bool(self.winner) or self.turn == 81

    def legal_moves(self):
        if self.is_over():
            return []
        f = self.active_field()
        return [cell(i, j) for i in (INDICES if f is None else (f,))
                for j in INDICES if self.at(i, j) == EMPTY]

    def play(self, m):
        if self.is_over() or not 0 <= m < 81:
            raise ValueError('game over or bad cell')
        i, j = coords(m)
        if self.active_field() not in (None, i) or self.at(i, j) != EMPTY:
            raise ValueError('illegal move')
        side = self.to_move
        x, o, owners = self.xm, self.om, self.owner
        new = (x if side == X else o)[i] | (1 << j)
        if side == X:
            x = replace(x, i, new)
        else:
            o = replace(o, i, new)
        result = EMPTY
        if owners[i] == EMPTY and has_line(new):
            owners = replace(owners, i, side)
            if has_line(sum(1 << k for k in INDICES if owners[k] == side)):
                result = side
        return State(x, o, owners, self.turn+1, m, result)


def x_policy(s):
    """The 43-ply attack in PROOF.md. Call on positions reached by the policy."""
    f = s.active_field()
    if s.turn == 0:
        return cell(4, 4)
    if s.turn < 16:
        return cell(f, 4)
    if s.turn == 16:
        return cell(f, f)
    b, = [i for i in INDICES if i != 4 and s.at(i, 4) != X]
    d = 8-b
    k = d if f is None else f
    return cell(k, b if s.at(k, b) == EMPTY else d)

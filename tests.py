"""Focused tests for the rules and the reference attack."""
import unittest
import gzip
from pathlib import Path
import rules as r
import upper


class GameTests(unittest.TestCase):
    def test_opening(self):
        start = r.State.initial()
        self.assertEqual(start.legal_moves(), list(range(81)))
        for m in start.legal_moves():
            nxt = start.play(m)
            self.assertEqual(nxt.active_field(), m % 9)
            self.assertEqual(len(nxt.legal_moves()), 8 if m % 10 == 0 else 9)
        with self.assertRaises(ValueError):
            start.play(40).play(40)
        with self.assertRaises(ValueError):
            start.play(40).play(0)

    def test_won_but_open(self):
        # O wins field 4 by 42, then X can still send O to 4.
        s = r.replay([40, 36, 4, 37, 13, 38, 22])
        self.assertEqual(s.owner[4], r.O)
        self.assertEqual(s.active_field(), 4)
        self.assertIn(39, s.legal_moves())
        self.assertEqual(s.play(39).owner[4], r.O)

    def test_owner_is_permanent(self):
        # O completes 345 in field 0. Later X completes 012 in it.
        game = '00 03 30 04 40 05 50 06 67 70 01 10 02'
        moves = [r.cell(*map(int, pair)) for pair in game.split()]
        s = r.replay(moves[:6])
        t = r.replay(moves)
        self.assertEqual(s.owner[0], r.O)
        self.assertTrue(r.has_line(t.xm[0]))
        self.assertTrue(r.has_line(t.om[0]))
        self.assertEqual(t.owner[0], r.O)

    def test_full_destination(self):
        # Leave the loop of 1 until last. X plays it to fill its own field.
        s = r.State.initial()
        for j in range(9):
            if j != 1:
                s = s.play(r.cell(1, j)).play(r.cell(j, 1))
        self.assertEqual(s.legal_moves(), [10])
        self.assertIsNone(s.play(10).active_field())
        self.assertEqual(len(s.play(10).legal_moves()), 64)

    def test_square_symmetry(self):
        lines = set(map(frozenset, r.LINES))
        self.assertEqual(len(set(r.SYMMETRIES)), 8)
        for p in r.SYMMETRIES:
            self.assertEqual(sorted(p), list(range(9)))
            self.assertEqual({frozenset(p[j] for j in line) for line in lines}, lines)

    def test_known_finish(self):
        game = '44 46 64 47 74 48 84 41 14 42 24 43 34 45 54 40 00 01 10 02 20 03 30 05 50 06 60 07 70 08 80 04 88 81 18 83 38 85 58 87 78 82 28'
        s = r.State.initial()
        for pair in game.split():
            m = r.cell(*map(int, pair))
            if s.to_move == r.X:
                self.assertEqual(r.x_policy(s), m)
            s = s.play(m)
        self.assertEqual((s.winner, s.turn), (r.X, 43))
        self.assertEqual(s.legal_moves(), [])
        with self.assertRaises(ValueError):
            s.play(0)

    def test_upper(self):
        data = gzip.decompress(Path('certs/upper43.ut3.gz').read_bytes())
        self.assertEqual(upper.build(), data)
        with self.assertRaises(ValueError):
            upper.build(41)


if __name__ == '__main__':
    unittest.main(verbosity=2)

"""Independent reference checks for the F₁ ordered calibration search."""
from fractions import Fraction as Q
import unittest

from f1_interior_tails import (CODIM, E, F, H, LABELS, ZERO, energy, frame,
                               inverse, matrix, packet, proper)


class InteriorTails(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(frame())
        cls.queries = [{"target": "X1", "genus": 2, "class": list(b), "insertions": list(map(list, m))}
                       for b, m in cls.rows]
        cls.data = packet(cls.queries)

    def test_signed_matrices(self):
        # F1LineSingleton.weights, F1EnergyFourSingletonTails.weights and
        # F1HigherExceptional.weights, with input first, then raised output.
        tables = {
            E: ["0 0 -1 -2", "0 0 0 0", "0 0 -1 -1", "0 0 0 0"],
            F: ["-1 -1 -1 0", "1 0 1 -1", "1 1 0 1", "0 1 -1 1"],
            H: ["0 0 2 3", "-1 -2 0 -3", "-1 -2 1 -2", "1 1 0 1"],
            (2, 0): ["0 0 3/4 1/2", "0 0 0 0", "0 0 1/2 1/4", "0 0 0 0"],
            (0, 2): ["-5/4 -3/8 -3/8 0", "1/2 -1/2 3/4 -3/8", "1/2 3/4 -1/2 3/8", "0 1/2 -1/2 1/4"],
            (2, 1): ["-5/4 -3/4 -1/2 -3/4", "0 0 0 0", "-1/2 -1/4 -1/4 -1/4", "0 0 0 0"],
            (3, 0): ["0 0 -11/36 -13/108", "0 0 0 0", "0 0 -1/6 -1/18", "0 0 0 0"],
            (4, 0): ["0 0 25/288 7/288", "0 0 0 0", "0 0 1/24 1/96", "0 0 0 0"],
        }
        for b, table in tables.items():
            for col, line in zip(LABELS, table):
                for row, expected in zip(LABELS, line.split()):
                    order = energy(b) + CODIM[row] - CODIM[col]
                    for n in range(1, 7):
                        self.assertEqual(matrix(n, b, row, col), Q(expected) if order == n else 0,
                                         (n, b, row, col))

    def test_square_ancestors(self):
        # FiberInteriorPairs.Frame.squareKey and DoubleExceptionalInteriorPairs.Frame.squareKey.
        # Compare inverse transfer to the proved graph sums, not to another inverse.
        solve = inverse(self.rows)

        def check(b, extra, expected):
            terms = list(zip((("H", 2), ("E1", 2), ("unit", 3)), [extra]*3))
            for marks, value in zip(terms, expected.split()):
                actual = solve((b, tuple(sorted(marks))))
                self.assertEqual(actual, {None: Q(value)} if Q(value) else {}, (b, marks))

        check(ZERO, ("unit", 0), "-1/960 -1/2880 7/720")
        check(E, ("E1", 0), "0 1/240 -5/576")
        check(F, ("pt", 0), "1/240 1/240 7/1440")
        check(F, ("H", 1), "1/96 -1/240 -1/20")
        check(F, ("E1", 1), "-1/240 -3/160 -1/20")
        check(F, ("unit", 2), "-5/72 -5/72 0")
        check((2, 0), ("H", 1), "0 0 0")
        check((2, 0), ("E1", 1), "0 -47/1440 101/5760")
        check((2, 0), ("unit", 2), "0 139/5760 -29/5760")

    def test_exact_order_and_curve(self):
        for replacement in (dict(self.queries[0], insertions=[["unit", 5], ["unit", 2]]),
                            dict(self.queries[0], **{"class": [2, 1]}),
                            dict(self.queries[0], target="X2")):
            with self.assertRaises(ValueError):
                packet([replacement] + self.queries[1:])

    def test_recursive_support(self):
        keys = self.data["proper_ancestors"]
        rows = self.data["ordered"]
        self.assertEqual(len(keys), 149)
        self.assertEqual(len({r["leading"] for r in rows}), 123)
        self.assertEqual(sum(not r["correction"]["leading"] for r in rows), 171)
        self.assertEqual(sum(len(r["cuts"]) for r in rows), 3012)
        for (b, m), row in zip(self.rows, rows):
            c, n = self.rows[row["leading"]]
            self.assertEqual(b, c)
            self.assertCountEqual(m, n)
            for i, _ in row["correction"]["leading"]:
                self.assertLess(energy(self.rows[i][0]), energy(b))
            # Probe independent signed ancestor assignments, preserving cut multiplicity.
            def ev(form):
                return Q(*form["constant"]) + sum((2*j-173)*Q(*w) for j, w in form["leading"])
            total = sum(Q(*w)*ev(keys[k]["candidate"]) for k, w in row["cuts"])
            self.assertEqual(total, ev(row["correction"]))

    def test_simultaneous_cuts(self):
        # Two E tails at 2E can both consume one exceptional power.
        terms = list(proper((2, 0), (("E1", 1), ("E1", 2))))
        self.assertIn(((ZERO, (("E1", 0), ("E1", 1))), 1), terms)
        self.assertIn(((ZERO, (("E1", 0), ("E1", 1))), Q(1, 2)), terms)

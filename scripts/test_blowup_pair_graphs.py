"""Regression tests against existing signed graphs, including zeros and branch powers."""
import unittest
from fractions import Fraction as Q

from blowup_pair_graphs import Contractions, boundary, sort_code


class GraphTerms(unittest.TestCase):
    def setUp(self):
        self.f = Contractions("X1")
        self.r = Contractions("X2")

    def query(self, b, a, c):
        return {"genus": 2, "target": "X1" if len(b) == 2 else "X2",
                "class": b, "insertions": [a, c]}

    def test_raw_order(self):
        self.assertEqual([g["index"] for g, w in boundary("square")],
                         [5, 6, 7, 9, 11, 12, 13, 14, 15, 16])
        self.assertEqual([g["index"] for g, w in boundary("product")],
                         [8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27,
                          28, 29, 30, 31, 32, 33, 34, 35, 36, 37])
        self.assertLess(sort_code((3, 2), 4), sort_code((2, 2), 4))

    def test_two_exceptional_high_squares(self):
        # DoubleExceptionalInteriorPairs.HighSquares.highParts
        expected = [
            "0 0 0 0 0 0 0 0 0 0 0",
            "0 155/67392 35/33696 23/112320 -41/71604 35/33696 31/2808 749/84240 101/5728320 1/8320 1/18720",
            "0 0 0 0 41/143208 -7/22464 -31/11232 -749/336960 -101/11456640 0 -1/56160"]
        for mark, parts in zip((("H", 2), ("E1", 2), ("unit", 3)), expected):
            q = self.query([2, 0], ("unit", 2), mark)
            self.assertEqual(self.f.parts(q), list(map(Q, parts.split())))

    def test_fiber_products(self):
        # FiberInteriorPairs.Products.productParts has both constant and positive terms.
        for label, first in (("H", -Q(1, 320)), ("E1", -Q(1, 960))):
            zero = self.query([0, 0], ("unit", 1), (label, 1))
            self.assertEqual(self.f.parts(zero), [first] + [0]*24)
            fiber = self.query([0, 1], (label, 1), ("pt", 1))
            a = [Q(-1, 480), Q(-161, 12960), Q(-161, 12960), Q(5, 162)]
            self.assertEqual(self.f.parts(fiber), a+[0]*7+[Q(13, 4320)]+[0]*13)

    def test_both_ruling_frames(self):
        # RulingPairs.UnitPoint.signed_parts, using the absolute class at each evaluation.
        for b in ([0, 1, 1], [1, 0, 1]):
            for j, scale in ((0, 1), (1, 3)):
                q = self.query(b, ("unit", 3-j), ("pt", j))
                v = [0, Q(155, 50544), Q(35, 25272), Q(23, 56160)] + [0]*7
                self.assertEqual(self.r.parts(q), [scale*w for w in v])

    def test_missing_hypotheses(self):
        for q in (self.query([1, 1], ("unit", 1), ("pt", 1)),
                  self.query([1, 0, 1], ("unit", 3), ("pt", 0)),
                  self.query([0, 1], ("unit", -1), ("pt", 4))):
            with self.assertRaises(ValueError):
                self.f.parts(q)
        with self.assertRaises(ValueError):
            self.f.vertex(0, (1, 1), (("H", 0),))

    def test_tail_sign_and_zero_source(self):
        # The first square column is the moved rational tail, before the boundary graphs.
        q = self.query([1, 1], ("pt", 0), ("pt", 2))
        self.assertEqual(self.f.parts(q)[0], -Q(1, 960))
        self.assertEqual(self.f.parts(q), self.f.parts(dict(q, insertions=q["insertions"][::-1])))
        self.assertEqual(self.f.parts(self.query([3, 0], ("H", 1), ("H", 3))), [0]*11)

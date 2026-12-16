"""Regression controls for the two-character check of blowup drafts."""
from fractions import Fraction as Q
import json
import unittest

from blowup_character_sum import ONE, RationalFunction, power
from blowup_localization_check import ENV, Localization, genus_one, profiles


class Characters(unittest.TestCase):
    def test_cross_multiplication(self):
        a, b = (Q(-2, 3), Q(1, 2)), (0, -3)
        x, y = (RationalFunction({p: Q(1)}) for p in ((1, 0), (0, 1)))
        u, v = x*a[0]+y*a[1], y*(-3)
        value = power(a, -2)*power(b, 2)+power(b, -1)*power(a, 1)
        self.assertEqual(value.fraction(), v*v/(u*u)+u/v)
        self.assertEqual((power(a, -2)*power(a, 2)).constant(), 1)
        self.assertEqual((power(b, -3)*power(b, 3)).constant(), 1)

    def test_full_sum(self):
        x, y, z = (1, 0), (0, 1), (1, 1)
        left = power(x, 1)*power(z, -1)
        right = power(y, 1)*power(z, -1)
        for term in (left, right):
            with self.assertRaisesRegex(ValueError, "Residual"):
                term.constant()
        self.assertEqual((left+right).constant(), 1)
        with self.assertRaisesRegex(ValueError, "Wrong total degree"):
            power(y, 1).constant()
        with self.assertRaisesRegex(ValueError, "Inhomogeneous"):
            _ = ONE+power(x, 1)
        with self.assertRaisesRegex(ValueError, "Zero character"):
            power((0, 0), -1)


class FixedLoci(unittest.TestCase):
    def test_symmetries(self):
        e = ((1, 3), 1, (1, 0))
        double = ((1, 3), 2, (1, 0))
        self.assertEqual([q for _, q in profiles((double,))], [Q(1, 2)]*3)
        for n in (2, 3):
            # With two vertices parallel covers contribute b1 = n-1.
            parallel = [(v, m) for v, m in profiles((e,)*n) if len(v) == 2]
            self.assertEqual(len(parallel), 4-n)
            for v, m in parallel:
                self.assertEqual(sum(g for _, g, _ in v), 3-n)
                self.assertEqual(m, Q(1, 2 if n == 2 else 6))
        trees = [m for v, m in profiles((e, e)) if len(v) == 3]
        self.assertEqual(sorted(trees), [Q(1, 2)]*4+[1]*4)

    def test_disconnected_support(self):
        l = Localization("X2")
        totals, count = l.evaluate((1, 2, 0), [(("unit", 5),)])
        self.assertEqual(count, 0)
        self.assertEqual(next(iter(totals.values())).constant(), 0)
        self.assertTrue(any(l.graphs((1, 1, 1))))

    def test_genus_one(self):
        self.assertEqual(genus_one((0, 0), (1, 1, 1)), Q(1, 12))
        self.assertEqual(genus_one((0, 1), (0, 1, 1)), Q(1, 12))
        self.assertEqual(genus_one((1, 1), (0, 0)), 0)

    def test_archived_controls(self):
        for tag, name, i in [("X1", "f1-energy-four-singletons", 0),
                             ("X2", "bl2-positive-plane-energy-two-pairs", 102)]:
            case = json.loads((ENV/f"gkm-{name}.json").read_text())["cases"][i]
            self.assertEqual((case["target"], case["genus"]), (tag, 2))
            marks = tuple(zip(case["labels"], case["powers"]))
            totals, count = Localization(tag).evaluate(tuple(case["class"]), [marks])
            self.assertGreater(count, 0)
            self.assertEqual(totals[marks].constant(), Q(*case["ordinary"]))

    def test_invalid_requests(self):
        l = Localization("X1")
        single = (("pt", 3),)
        for cls in ((0, 0), (-1, 1), (0, 1, 1), (1, 2), (True, 0)):
            with self.assertRaisesRegex(ValueError, "Outside"):
                l.evaluate(cls, [single])
        for bad in ([], [single, single], [(("E2", 0),)], [(("unit", -1),)],
                    [(("H", True),)], [()], [single*3]):
            with self.assertRaises(ValueError):
                l.evaluate((1, 1), bad)


if __name__ == "__main__":
    unittest.main()

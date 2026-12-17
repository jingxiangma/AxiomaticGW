"""Exact cancellation and binding tests for the recorded blowup character sums."""
from fractions import Fraction
import unittest

import check_blowup_specialization as check


class BlowupSpecialization(unittest.TestCase):
    def setUp(self):
        self.data = check.decode(check.pinned(check.BASE / "character-sums.json", check.PIN))
        self.rows = self.data["packets"][0]["rows"]

    def test_all_ordered_results(self):
        self.assertEqual(check.compare(self.data), {"f1-line": 45, "bl2-triple": 44})
        unit = self.data["packets"][1]["rows"][0]
        self.assertTrue(unit["denominator_factors"])
        self.assertEqual(check.specialize(unit), Fraction(-431, 51840))

    def test_reversed_insertions(self):
        self.rows[0]["query"]["insertions"].reverse()
        with self.assertRaisesRegex(ValueError, "Misbound ordered query"):
            check.compare(self.data)

    def test_repeated_index(self):
        self.rows[1] = self.rows[0]
        with self.assertRaisesRegex(ValueError, "Missing or repeated"):
            check.compare(self.data)

    def test_wrong_constant(self):
        row = self.rows[0]
        row["numerator"] = [2 * c for c in row["numerator"]]
        with self.assertRaisesRegex(ValueError, "Different ordinary result"):
            check.compare(self.data)

    def test_uncancelled_pole(self):
        row = self.rows[0]
        row["numerator"][0] += 1
        with self.assertRaisesRegex(ValueError, "vanishing denominator"):
            check.specialize(row)

    def test_zero_factor(self):
        self.rows[0]["denominator_factors"][0] = [0, 0]
        with self.assertRaisesRegex(ValueError, "Zero denominator"):
            check.specialize(self.rows[0])

    def test_boolean_coefficient(self):
        self.rows[0]["numerator"][0] = False
        with self.assertRaisesRegex(ValueError, "exact integer"):
            check.specialize(self.rows[0])


if __name__ == "__main__":
    unittest.main()

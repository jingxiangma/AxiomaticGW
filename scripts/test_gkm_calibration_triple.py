#!/usr/bin/env python3
"""Offline checks for the E1 + E2 + L sewing packet."""
import itertools
import json
import unittest

from check_gkm_inputs import RationalFunction, polynomial
from gkm_calibration_triple import EMPTY, FIRST, HIGHER, KEYS, OUTPUT, archive, emit


class CalibrationTripleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first, cls.higher = FIRST.read_bytes(), HIGHER.read_bytes()
        cls.rows = archive(cls.first, cls.higher)

    def test_bound_rows(self):
        self.assertEqual(emit(self.first, self.higher), OUTPUT.read_text())
        axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        triple = (1, 1, 1)
        curves = axes + [tuple(1 - x for x in b) for b in axes] + [triple]
        self.assertEqual(KEYS, [(b, p) for p in (1, 2) for b in curves] + [(triple, 3)])
        self.assertEqual(EMPTY, KEYS[12])
        self.assertEqual(set(self.rows), set(KEYS) - {KEYS[12]})
        for k, r in self.rows.items():
            self.assertEqual((r["target"], r["basis"]), ("X2", ["unit", "H", "E1", "E2", "pt"]))
            self.assertEqual((tuple(r["class"]), r["tail_psi_power"] + 1), k)
        for name in ("paired_equivariant", "operator_equivariant"):
            self.assertTrue(all(not q["numerator"] for row in self.rows[KEYS[5]][name] for q in row))

    def test_digest_binds_even_an_equivalent_report(self):
        with self.assertRaisesRegex(ValueError, "first report digest"):
            emit(self.first + b"\n", self.higher)
        with self.assertRaisesRegex(ValueError, "higher report digest"):
            emit(self.first, self.higher + b"\n")

    def test_lost_character_in_cubic_operator(self):
        report = json.loads(self.higher)
        row = next(r for r in report["cases"] if r["target"] == "X2"
                   and r["class"] == [1, 1, 1] and r["inverse_loop_power"] == 3)
        # The ordinary constant term alone cannot see (v-u)^2.
        row["operator_equivariant"][0][4]["numerator"] = []
        with self.assertRaisesRegex(ValueError, "Incorrect inverse-metric contraction"):
            emit(self.first, json.dumps(report).encode())

    def test_ordered_sewing(self):
        def entry(k, field, i, j):
            if k == EMPTY:
                return 0
            q = self.rows[k][field][i][j]
            return RationalFunction(polynomial(q["numerator"]), polynomial(q["denominator"]))

        # Enumerate all proper splittings independently of the row order.
        cuts = [(b, tuple(1 - x for x in b)) for b in itertools.product(range(2), repeat=3)
                if 0 < sum(b) < 3]
        for power in (2, 3):
            key = ((1, 1, 1), power)
            corrections = []
            for i, j in itertools.product(range(5), repeat=2):
                endpoint = entry(key, "paired_equivariant", i, j)
                endpoint += (-1)**power * entry(key, "paired_equivariant", j, i)
                cross = sum((-1)**k * entry((a, k), "paired_equivariant", h, i)
                            * entry((b, power - k), "operator_equivariant", h, j)
                            for a, b in cuts for k in range(1, power) for h in range(5))
                self.assertEqual(endpoint + cross, 0, (power, i, j))
                if cross != 0:
                    corrections.append(cross)
            self.assertTrue(corrections)
            if power == 3:
                self.assertTrue(any(q.ordinary() == 0 for q in corrections))


if __name__ == "__main__":
    unittest.main()

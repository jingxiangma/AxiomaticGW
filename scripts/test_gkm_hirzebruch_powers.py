"""Offline checks of the F1 double exceptional descendants and their attaching integrals."""

from fractions import Fraction
import os
import subprocess
import unittest
from unittest.mock import patch

from check_gkm_inputs import ROOT, character
from check_gkm_hirzebruch_first import predict
from check_gkm_hirzebruch_tails import predictions, totals
from export_gkm_inputs import digest
from gkm_hirzebruch_elliptic_replay import _incidence
from gkm_hirzebruch_elliptic_validation import ordered_rows, validate
from gkm_novikov_action import request
from gkm_semisimple_action import power
from gkm_stable_locus_factor_lean import literal
from gkm_stable_locus_replay import fraction


class HirzebruchPowers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = (ROOT / "environments/gkm-hirzebruch-two/elliptic.json").read_bytes()
        packet = validate(raw, request("X1", 2, 2))
        cls.rows = list(ordered_rows(packet))

    def test_first_and_moving_tips(self):
        # The primary multipliers use the oriented wall, independently of
        # the archived half-edge weights used by the raw-term predictor.
        for reverse, slot, row in self.rows:
            w = character([-1, 1] if reverse else [1, -1])
            factor = (w / 2, w / 2, w, 0, w * -1, w, w, 0)[slot]
            for k in ((1,) if slot in (0, 2, 5) else range(1, 8)):
                with self.subTest(reverse=reverse, slot=slot, power=k):
                    expected = [power(factor, k) * fraction(v) for v in row["native_integral"]]
                    self.assertEqual(predict(row, k), expected)

    def test_retained_mark_top_terms(self):
        for reverse, slot, row in self.rows:
            if slot not in (0, 2, 5):
                continue
            terms = {(t["hodge"], *t["flags"]): fraction(t["coefficient"]) for t in row["terms"]}
            if slot == 5:
                # On Mbar(1,3), psi_old^2 psi_flag integrates to twice
                # the integral of psi_old^2 lambda or psi_old^3.
                second = 2 * (terms[0, 0, 1] + terms[0, 1, 0]) + terms[1, 0, 0]
                third = terms[0, 0, 0]
            else:
                second, third = terms[0, 0], 0
            for k, value in ((2, second), (3, third), (4, 0), (7, 0)):
                with self.subTest(reverse=reverse, slot=slot, power=k):
                    expected = [fraction(v) * value / 24 for v in row["insertions"]]
                    self.assertEqual(predict(row, k), expected)

    def test_symbolic_totals(self):
        for k, nonzero, totals in (
            (1, 24, [0, 0, 0, 0]),
            (2, 24, [0, 0, Fraction(-1, 16), 0]),
            (3, 16, [Fraction(-7, 96), 0, character([1, 1]) / 96, 0]),
        ):
            with self.subTest(power=k):
                values = [predict(row, k) for _, _, row in self.rows]
                self.assertEqual(sum(v != 0 for row in values for v in row), nonzero)
                self.assertEqual([sum(column) for column in zip(*values)], totals)

    def test_reject_out_of_scope_powers(self):
        for k in (-1, 0, True, 1.0):
            with self.subTest(power=k), self.assertRaises(ValueError):
                predict(self.rows[0][2], k)
            with self.subTest(power=k), self.assertRaises(ValueError):
                predictions(k)

    def test_higher_symbolic_totals(self):
        # Independent native polynomials, ordered from highest to lowest x power.
        x, y = character([1, 0]), character([0, 1])

        def form(coeffs):
            return sum(c * power(x, len(coeffs) - 1 - i) * power(y, i) for i, c in enumerate(coeffs))

        for n, d, unit, exceptional in (
            (4, 192, [17, 17], [-1, 30, -1]),
            (5, 384, [-39, 50, -39], [-1, -13, -13, -1]),
            (6, 768, [77, -77, -77, 77], [-1, 128, -254, 128, -1]),
            (7, 1536, [-159, 512, -706, 512, -159], [-1, -59, 60, 60, -59, -1]),
        ):
            with self.subTest(power=n):
                values = [predict(row, n) for _, _, row in self.rows]
                self.assertEqual(sum(v != 0 for row in values for v in row), 12)
                self.assertEqual([sum(column) for column in zip(*values)],
                                 [form(unit) / d, 0, form(exceptional) / d, 0])


class HirzebruchTails(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("GKM_QUADRATIC_LEAN") == "1", "Enable full Lean replays")
    def test_kernel_inventory_order(self):
        # Retain the actual labelled records that the checker hashes into its keys.
        with patch("check_gkm_hirzebruch_tails.digest", wraps=digest) as hashed:
            keys = list(predictions(1))
        rows = [call.args[0] for call in hashed.call_args_list]
        self.assertEqual(keys, list(map(digest, rows)))
        self.assertEqual(keys, list(predictions(7)))
        original = literal(map(_incidence, rows))
        # Swap the two labels on both split doubles. This preserves the inventory
        # up to permutation and tests that Lean checks the exact slot order.
        for row in (rows[0], rows[7]):
            a, b = row["vertices"]
            a["marks"], b["marks"] = b["marks"], a["marks"]
        self.assertCountEqual(keys, list(map(digest, rows)))
        altered = literal(map(_incidence, rows))
        source = f"""import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailSupport
open AxiomaticGW.GKM.HirzebruchTwoWindow.TwoPoint
example : enumerate = {original} := by decide +kernel
example : enumerate ≠ {altered} := by decide +kernel
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT, input=source, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_inventory(self):
        for n in (1, 2, 7, 15):
            rows = predictions(n)
            self.assertEqual(len(rows), 14)
            kinds = [kind for kind, _, _, value in rows.values() if value != 0]
            expected = ["split double", "center to leaf", "distinct leaves"]
            if n == 1:
                expected.append("same center")
            self.assertCountEqual(kinds, expected * 2)

    def test_first_matrix(self):
        denominator = 2 * power(character([1, -1]), 2)
        entries = totals(predictions(1))
        for (i, j), value in entries.items():
            expected = (1 if i != j else -1) if i in (1, 3) and j in (1, 3) else 0
            self.assertEqual(value * denominator, expected)

    def test_higher_matrices(self):
        for n in (*range(2, 8), 15):
            entries = totals(predictions(n))
            self.assertEqual({ij for ij, v in entries.items() if v != 0}, {(1, 1), (1, 3), (3, 1), (3, 3)})
            for p, q, w, t in ((1, 3, character([1, -1]), character([0, 1])),
                               (3, 1, character([-1, 1]), character([1, 0]))):
                with self.subTest(power=n, start=p):
                    self.assertEqual(entries[p, q] * power(w, 4),
                                     power(w, n) * (character([1, 1]) / 2**n + t * -1))
                    self.assertEqual(entries[q, q] * power(w, 4), power(w, n) * t / 2)


if __name__ == "__main__":
    unittest.main()

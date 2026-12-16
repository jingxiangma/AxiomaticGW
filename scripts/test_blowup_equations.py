"""Coefficient checks against pre-existing blowup fixtures, including zero slots."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
import re
import unittest

from blowup_bp_columns import Columns, canonical
from blowup_pair_graphs import ENV
from explore_surface_bp import EXPECTED_CASES
from prepare_blowup_bp import requests, scalar
from prepare_blowup_l24 import Hyperplane, frame, requests as hyperplanes


class CanonicalTest(unittest.TestCase):
    def test_normalized_bp(self):
        raw = (ENV/"surface-bp-normalized-exploration.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(),
                         "b5b587e97e3a6c649b6c250de63b9f3fd49c82b2597fa3d0f5d8ce615c3b2505")
        by_rank = {1: Columns("X1", 2), 2: Columns("X2", 2)}
        count = 0
        for case in json.loads(raw)["cases"]:
            r, b, n, labels = EXPECTED_CASES[case["name"]]
            if not r:
                continue
            count += 1
            c = by_rank[r]
            self.assertEqual(c.deg[b]-1, n)
            actual = defaultdict(Q)
            for j in range(20):
                for key, w in c.column(j, labels).get(b, {}).items():
                    actual[key] += w
            expected = {}
            for t in case["equation"]:
                key = None
                if t["monomial"]:
                    (kind, g, curve, marks), = t["monomial"]
                    key = canonical(((kind, g, tuple(curve), tuple(map(tuple, marks))),))
                expected[key] = Q(*t["coefficient"])
            self.assertEqual({k:v for k,v in actual.items() if v}, expected)
        self.assertEqual(count, 8)

    def test_l24_full_frame(self):
        raw = (ENV.parent/"AxiomaticGW/Surfaces/Fixtures/BlowupTwoLineL24/Candidates.lean").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(),
                         "c13574b2312a314578212a9ccb9b343980e4048f4b6a6c9f612255cf958191ea")
        expected = {}
        for block, code in re.findall(r"def block(\d+) : ℕ → ℚ\n(.*?)  \| _ => 0", raw.decode(), re.S):
            for j, a, b in re.findall(r"\| (\d+) => \((-?\d+) / (\d+)\)", code):
                expected[32*int(block)+int(j)] = Q(int(a), int(b))
        self.assertEqual(len(expected), 180)
        self.assertEqual(sum(expected.values()), Q(7, 2880))
        self.assertEqual(len(frame()), 815)
        c, d = Hyperplane("X2", 2), Hyperplane("X1", 4)
        for j in range(815):
            self.assertEqual(c.position(j).get((1, 0, 1), {}).get(None, 0), expected.get(j, 0), j)
            self.assertEqual(d.position(j).get((2, 1), {}).get(None, 0), 0, j)

    def test_routing(self):
        for tag, count in [("X1", 136), ("X2", 1805)]:
            plan = list(requests(tag))+list(hyperplanes(tag))
            self.assertEqual(len(plan), count)
            self.assertEqual(len({i for i, *_ in plan}), count)
            self.assertEqual(len({key for _, _, key, *_ in plan}), count)
            self.assertTrue(all(r[1]["target"] == tag for r in plan))
            self.assertFalse(any(r[2][0] == (0, 1, 1) and r[2][1] == "pt" for r in plan))

    def test_shifted_markings(self):
        c = Columns("X1", 5)
        r = next(hyperplanes("X1"))
        out = scalar(c.deg, r, {r[2]: {0: Q(-1)}}, {}, 815)
        self.assertEqual(out["points"], 3)
        self.assertEqual(out["source"], (1, 2))

    def test_mutations(self):
        c = Columns("X1", 4)
        r = next(requests("X1"))
        b, sector = r[2]
        good = {r[2]: {3: r[-1]}}
        self.assertEqual(scalar(c.deg, r, good, {})["solution"], "0")
        with self.assertRaisesRegex(ValueError, "Pivot"):
            scalar(c.deg, r, {r[2]: {3: -r[-1]}}, {})
        with self.assertRaisesRegex(ValueError, "Out-of-order"):
            scalar(c.deg, r, {**good, (b, "E1"): {2: Q(1)}}, {})
        with self.assertRaisesRegex(ValueError, "differs"):
            scalar(c.deg, r, good, {b: {sector: Q(1)}})


if __name__ == "__main__":
    unittest.main()

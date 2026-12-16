"""Regress the marked projector scalars, including every nonzero summand."""

from copy import deepcopy
import json
import os
from pathlib import Path
import unittest

from check_gkm_inputs import RationalFunction as RF, character
import gkm_primitive_cubic_moment as moment
import gkm_semisimple_action as jet


PIN = "f94ad99fc37944d14743d4c9d63eb4efa50a5f4b1afb8a33aa4382a50ff96205"
REPORT = jet.INPUT.with_name("gkm-primitive-cubic-moment.json")


class PrimitiveCubicMoment(unittest.TestCase):
    def test_one_flag_integrals(self):
        # Expand GenusTwoClassicalAncestors.weight before canceling poles.
        # The two genera use the same outgoing flag and Euler normalization.
        frames, _ = moment._frames()
        for frame in frames:
            for edge in frame["edges"]:
                if sum(edge["class"]) != 1:
                    continue
                for endpoint, sign in (("source", 1), ("target", -1)):
                    p = edge[endpoint]
                    u, v = map(character, frame["tangent_characters"][p])
                    w = sign * character(edge["weight"])
                    self.assertIn(w, (u, v))
                    e = u * v
                    one = RF.constant(1)
                    h = one / u + one / v
                    moments = [-1 * h / 2880, 7 * e * h * h / 5760, -1 * (u + v) / 480, e / 1152]
                    elliptic = (e / w + (-1) * (u + v)) / (24 * w)
                    genus_two = e * sum(m / jet.power(w, k + 2) for k, m in enumerate(moments))
                    self.assertEqual(elliptic * 24, -1)
                    self.assertEqual(genus_two * 1152 * w, 1)

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Requires pinned Sage Python and local producer")
    def test_native_regeneration(self):
        raw = moment.export(Path(os.environ["GKM_PRODUCER"]))
        self.assertEqual(jet.sha(raw), PIN)


class PrimitiveCubicEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = REPORT.read_bytes()
        cls.data = moment.validate(cls.raw)

    def test_exact_scope(self):
        self.assertEqual(jet.sha(self.raw), PIN)
        cases = self.data["cases"]
        self.assertEqual(len(cases), 26)
        self.assertEqual(len({(c["target"], tuple(c["class"])) for c in cases}), 6)
        self.assertEqual(sum(not c["loci"] for c in cases), 11)
        terms = [RF.from_json(row["equivariant"]) for c in cases for row in c["loci"]]
        self.assertEqual(len(terms), 54)
        self.assertTrue(all(x != 0 for x in terms))
        for case in cases:
            self.assertEqual(RF.from_json(case["equivariant"]), 0)
            self.assertEqual(RF.from_json(case["point_integral"]), 0)

    def test_same_total_wrong_signed_contributions(self):
        changed = deepcopy(self.data)
        rows = changed["cases"][0]["loci"]
        for row in rows[:3]:
            row["equivariant"] = jet.encode(-1 * RF.from_json(row["equivariant"]))
        self.assertEqual(sum(RF.from_json(r["equivariant"]) for r in rows), 0)
        with self.assertRaisesRegex(ValueError, "signed projector contribution"):
            moment.validate(json.dumps(changed).encode())

    def test_coverage_and_input_binding(self):
        for key, value in (("projector", False), ("powers", [0]), ("class", [2]),
                           ("point", [0, 2]), ("loci", []), ("euler", jet.encode(RF.constant(1))),
                           ("point_integral", jet.encode(RF.constant(1)))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                changed = deepcopy(self.data)
                changed["cases"][0][key] = value
                moment.validate(json.dumps(changed).encode())
        for change in ({"input_sha256": "0" * 64}, {"proof_status": "kernel_checked"},
                       {"cases": self.data["cases"][:-1]}):
            with self.assertRaises(ValueError):
                moment.validate(json.dumps({**self.data, **change}).encode())


if __name__ == "__main__":
    unittest.main()

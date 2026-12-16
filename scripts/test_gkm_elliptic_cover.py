"""Check the full elliptic class on both sides of the forgetful map."""
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from check_gkm_inputs import RationalFunction
import gkm_elliptic_cover_class as exporter
from gkm_stable_locus_replay import fraction


ROOT = Path(__file__).resolve().parents[1] / "environments/gkm-elliptic-covers"
# Independently pin the native inventories, including all zero restrictions.
CASES = {
    "plane": ("4a9c1fa53638e37d68cf8abea254034344649ea3096a8aa3ed2a030c88593670", 12, 48),
    "exceptional": ("5de44745dd13ecb87a0eb8b8150738c88aed0b4ed08049abde97eef8e0fb7a5e", 4, 16),
    "strict-line": ("732247759312051cbe45cfe51d82e0f082b90b3c74531bb26a1565f9e4750d94", 4, 16),
    "exceptional-psi": ("c22ca8910a798500c68782ded4f591d38a7e58b9172dc569278fe692f739da9e", 4, 12),
    "exceptional-square": ("8ebc40e8d09bb8f3952fedc395bf34c8db237277171d48c3c6df3848feab5644", 4, 8),
    "second-exceptional-cubic": ("fedea49cce51fe9032b7016f12f8fc98eb6909e650fdffcfae327dfbca112b82", 4, 6),
    "ruling": ("fa246880f504ddcad68cfb3c5b46e766571192607294c58a863b70b54e1e5c59", 8, 24),
    "plane-high": ("1bf6595fe94bffa052206610d8c28ae99b14b0576c640e03207549415572f790", 12, 18),
    "strict-line-high": ("6d8fdb273eecbf070a563072d14e8a539ff5edc76987d35dc11465678f12c99f", 4, 6),
}


def inputs(name):
    return tuple((ROOT / name / file).read_bytes() for file in ("query.json", "inventory.json", "classes.json"))


def negate(value):
    if not value["numerator"]:
        raise AssertionError("Sign mutation must change a nonzero value")
    for _, coefficient in value["numerator"]:
        coefficient[0] *= -1


class EllipticCoverClass(unittest.TestCase):
    def test_native_packets(self):
        # The fundamental term can survive a zero integral. At higher powers
        # even the cotangent coefficient can depend on the two characters.
        expected = {
            "plane": (0, 0),
            "exceptional": (1, 0),
            "strict-line": (-1, 0),
            "exceptional-psi": (RationalFunction({(1, 0): -1, (0, 1): -1}), 2),
            "exceptional-square": (RationalFunction({(1, 1): -2}), 0),
            # This zero trace comes from cancellation with nonzero toric factors.
            "second-exceptional-cubic": (0, RationalFunction({(0, 2): 1})),
            "ruling": (RationalFunction({(1, 0): 2, (0, 1): -2}), -2),
            "plane-high": (0, -6),
            "strict-line-high": (RationalFunction({(4, 1): 1}), RationalFunction({(4, 0): -1})),
        }
        for name, (pin, count, terms) in CASES.items():
            with self.subTest(name=name):
                query, inventory, raw = inputs(name)
                self.assertEqual(hashlib.sha256(inventory).hexdigest(), pin)
                packet = json.loads(raw)
                self.assertEqual(packet["query"], json.loads(query))
                self.assertEqual(packet["proof_status"], "candidate_data")
                self.assertEqual(len(packet["loci"]), count)
                self.assertEqual([row["id"] for row in packet["loci"]],
                                 [row["id"] for row in json.loads(inventory)["loci"]])
                self.assertEqual(sum(len(row["terms"]) for row in packet["loci"]), terms)
                self.assertEqual((fraction(packet["constant"]), fraction(packet["psi"])), expected[name])
                self.assertEqual(24 * fraction(packet["native_integral"]), expected[name][1])
                for row in packet["loci"]:
                    self.assertEqual(fraction(row["psi"]), 24 * fraction(row["native_integral"]))

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Set GKM_PRODUCER under Sage Python")
    def test_live_export(self):
        for name in CASES:
            folder = ROOT / name
            with self.subTest(name=name):
                subprocess.run([sys.executable, "-B", exporter.__file__, folder / "query.json",
                                folder / "inventory.json", "--producer", os.environ["GKM_PRODUCER"],
                                "--output", folder / "classes.json", "--check"], check=True)


class EllipticCoverReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from gkm_elliptic_cover_replay import replay
        cls.replay = staticmethod(replay)

    def test_pinned_replay(self):
        for name, (pin, count, _) in CASES.items():
            with self.subTest(name=name):
                query, inventory, packet = inputs(name)
                request = json.loads(query)
                receipt = self.replay(query, inventory, packet, expected_sha256=pin, require_comparison=True)
                self.assertEqual(receipt["query"], request)
                self.assertEqual(receipt["status"], "kernel_checked")
                self.assertEqual(receipt["native_count"], count)
                expected_value = {"plane-high": [-1, 4], "exceptional-psi": [1, 12], "ruling": [-1, 12]}
                self.assertEqual(receipt["ordinary_value"], expected_value.get(name, [0, 1]))
                self.assertEqual(receipt["native_integral"], json.loads(packet)["native_integral"])
                self.assertGreaterEqual(receipt["audited_theorems"], len(receipt["theorems"]))
                for theorem in ("cover_permutation", "factor_order", "canonical_inventory",
                                "ordinary_native", "ordinary_inventory", "equivariant_inventory",
                                "hodge_inventory", "packet_binding"):
                    self.assertIn(theorem, receipt["theorems"])
                if name == "ruling":
                    # The fiber has energy two, beyond the first window on X1.
                    self.assertEqual(receipt["comparison_scope"], "primitive_graph")
                    expected = "primitive_class_inventory"
                else:
                    self.assertEqual(receipt["comparison_scope"], "bounded_packet")
                    self.assertIn("descendant_inventory", receipt["theorems"])
                    power = request["insertions"][0][1]
                    expected = "descendant_class_inventory" if power else "semisimple_inventory"
                self.assertIn(expected, receipt["theorems"])
                self.assertEqual(receipt["semisimple_comparison"], expected)

    def test_ruling_outside_packet(self):
        with self.assertRaisesRegex(ValueError, "outside the certified packet window"):
            self.replay(*inputs("ruling"), require_bounded_packet=True)

    def test_request_and_inventory_pin(self):
        query, inventory, packet = inputs("exceptional")
        with self.assertRaises(ValueError):
            self.replay(inputs("exceptional-psi")[0], inventory, packet)
        with self.assertRaises(ValueError):
            self.replay(query, inventory, inputs("exceptional-psi")[2])
        with self.assertRaises(ValueError):
            self.replay(query, inventory + b" ", packet, expected_sha256=CASES["exceptional"][0])

    def test_changed_high_power(self):
        query, data, packet = map(json.loads, inputs("strict-line-high"))
        # Both powers kill the retained marking and give the same flag profiles.
        # Relabel every request together, leaving the original moving-tip coefficients.
        query["insertions"][0][1] = 4
        data["query"] = packet["query"] = query
        for row in data["loci"]:
            row["request"].update(query)
        with self.assertRaisesRegex(ValueError, "Incorrect elliptic smoothing coefficient"):
            self.replay(json.dumps(query).encode(), json.dumps(data).encode(), json.dumps(packet).encode())

    def test_missing_zero_distribution(self):
        query, inventory, raw = inputs("strict-line")
        data, packet = json.loads(inventory), json.loads(raw)
        # Remove the same zero from both documents and repair the counts.
        # Neither the scalar nor either class coefficient can detect the loss.
        index = next(i for i, row in enumerate(data["loci"]) if row["status"] == "zero_insertion")
        missing = data["loci"].pop(index)
        held = packet["loci"].pop(index)
        self.assertEqual(held["id"], missing["id"])
        self.assertEqual(fraction(held["insertion"]), 0)
        data["native_count"] -= 1
        data["counts"]["zero_insertion"] -= 1
        with self.assertRaises(ValueError):
            self.replay(query, json.dumps(data).encode(), json.dumps(packet).encode())

    def test_signed_elliptic_flag(self):
        query, inventory, raw = inputs("exceptional-psi")
        packet = json.loads(raw)
        tip = next(r for r in packet["loci"] if r["marked_vertex"] != r["elliptic_vertex"])
        negate(tip["weight"])
        with self.assertRaises(ValueError):
            self.replay(query, inventory, json.dumps(packet).encode())

    def test_upstairs_degree_zero(self):
        query, inventory, raw = inputs("exceptional")
        packet = json.loads(raw)
        # The fundamental monomial on Mbar(1,2) pushes to zero. An altered
        # coefficient survives every check confined to the stabilized class.
        row = next(r for r in packet["loci"] if r["marked_vertex"] == r["elliptic_vertex"])
        term = next(t for t in row["terms"] if t["hodge"] == t["flag"] == 0)
        negate(term["coefficient"])
        with self.assertRaises(ValueError):
            self.replay(query, inventory, json.dumps(packet).encode())

    def test_stabilized_degree_zero(self):
        query, inventory, raw = inputs("exceptional-psi")
        packet = json.loads(raw)
        negate(packet["constant"])
        self.assertEqual(fraction(packet["native_integral"]), Fraction(1, 12))
        with self.assertRaises(ValueError):
            self.replay(query, inventory, json.dumps(packet).encode())


if __name__ == "__main__":
    unittest.main()

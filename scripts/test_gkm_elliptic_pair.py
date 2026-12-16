"""Two-marked elliptic cover regressions for the original labelled requests."""

from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

import gkm_elliptic_pair_class as exporter
from check_gkm_inputs import character
from gkm_elliptic_pair_validation import validate
import gkm_locus_inventory as native
from gkm_stable_locus_replay import fraction


ROOT = Path(__file__).resolve().parents[1] / "environments/gkm-elliptic-pairs"
# Independent inventory digest, native maps, upstairs terms, zero restrictions, ordinary limit.
CASES = {
    "plane": ("56025d66a7e79dc8663cd6bb8989bcd2fd9c42c941af5fb7eb0bd067460daaec",
              24, 120, 18, Fraction(0)),
    "exceptional": ("74dab0273c960b720486e8b6cc6b09b374768ab1c77ef3feae35a0e426c7718d",
                    8, 26, 0, Fraction(-1, 12)),
    "strict-line": ("b8955ed5a55dfe9a5efc8bd75ca069dba010edfdd79bf9e36e9219c97938e191",
                    8, 26, 6, Fraction(-1, 12)),
    "both": ("e62fac2460b3b1af56dafe8eb601c2a325566925fc97b7149588434cd4f64629",
             8, 18, 0, Fraction(1, 12)),
    "power5": ("7f70c6b76307b46cafd8178bc5f7bc653364402b9090e05e50f94503004a155e",
               8, 10, 0, Fraction(0)),
    "ruling": ("23a29abcd8e76a37f1452dfe17923eec0db91ba87462ab938ebafa1fc0c59c19",
               16, 52, 14, Fraction(-1, 12)),
}

PACKET_PINS = {
    "both": "97c99189c6b7d95dfe8e3281f507108c5917ed5e7f04db3fac8fb74658467247",
    "power5": "fbd6c8c795a6a8d9701a7d8f15bb98df5e2c97d22c58b32ef306e64c00056292",
    "ruling": "c848a4d745fff024c300d039717da4086595849109665629e2f20925093a2422",
    "plane": "c01cb09f77ac7e93335ff50dce9dbb711809ce79c940ccf4f8598020d00fb196",
    "exceptional": "d8f3c405e42f53dfc6f0b250510347cd4a5cb1143d07867169ee497513c8f1fb",
    "strict-line": "bfbcbcb867bcc68646ec6b315b4f67512bbe952bcd9649d644d0453f54a19184",
}


def inputs(name):
    return tuple((ROOT / name / file).read_bytes() for file in ("query.json", "inventory.json", "classes.json"))


def negate(value):
    if not value["numerator"]:
        raise AssertionError("Expected a nonzero coefficient")
    for _, coefficient in value["numerator"]:
        coefficient[0] *= -1


class EllipticPairClass(unittest.TestCase):
    def test_native_packets(self):
        for name, (pin, count, terms, zeros, value) in CASES.items():
            with self.subTest(name=name):
                raw = inputs(name)
                self.assertEqual(hashlib.sha256(raw[1]).hexdigest(), pin)
                self.assertEqual(hashlib.sha256(raw[2]).hexdigest(), PACKET_PINS[name])
                query, data, packet = map(json.loads, raw)
                self.assertEqual(validate(query, data, packet)["target"], query["target"])
                rows = packet["loci"]
                self.assertEqual(len(rows), count)
                self.assertEqual(Counter(tuple(row["marked_vertices"]) for row in rows),
                                 {marks: count // 4 for marks in product((0, 1), repeat=2)})
                self.assertEqual(sum(len(row["terms"]) for row in rows), terms)
                self.assertEqual(sum(fraction(row["insertion"]) == 0 for row in rows), zeros)
                self.assertEqual(data["counts"]["zero_insertion"], zeros)
                if name == "power5":
                    x, y, gap = character([1, 0]), character([0, 1]), character([1, -1])
                    self.assertEqual(fraction(packet["native_integral"]), x * y * gap * gap / 12)
                else:
                    self.assertEqual(fraction(packet["native_integral"]), value)

    def test_three_point_bubble(self):
        # Two plane loci on the boundary survive before the sum cancels.
        plane = json.loads(inputs("plane")[2])
        bubbles = [r for r in plane["loci"] if r["marked_vertices"] == [0, 0]]
        self.assertEqual(sum(fraction(r["native_integral"]) != 0 for r in bubbles), 2)
        for row in bubbles:
            self.assertEqual([(t["hodge"], t["flag"]) for t in row["terms"]], [(0, 0), (0, 1), (1, 0)])
            w = fraction(row["weight"])
            scale = fraction(row["moving_edge"]) * fraction(row["insertion"])
            self.assertEqual(fraction(row["terms"][0]["coefficient"]), scale * fraction(row["euler"]) / (-1*w*w))
        # A positive old cotangent kills the bubble even at nonzero restrictions.
        exceptional = json.loads(inputs("exceptional")[2])
        for row in exceptional["loci"]:
            if row["marked_vertices"] == [0, 0]:
                self.assertNotEqual(fraction(row["insertion"]), 0)
                self.assertEqual(row["terms"], [])

    def test_ordered_splits(self):
        # H and E2 are supported on opposite ends of the strict transform.
        rows = json.loads(inputs("strict-line")[2])["loci"]
        surviving = [r for r in rows if fraction(r["insertion"]) != 0]
        self.assertCountEqual([(r["marked_vertices"], len(r["terms"])) for r in surviving],
                              [([0, 1], 3), ([1, 0], 5)])
        for row in surviving:
            self.assertEqual(fraction(row["native_integral"]), Fraction(-1, 24))

    def test_three_marked_volume(self):
        # With both old marks retained and exponents (1,0), both top terms
        # on Mbar(1,3) have multiplicity two in units of the elliptic volume.
        rows = json.loads(inputs("exceptional")[2])["loci"]
        for row in rows:
            if row["marked_vertices"] == [1, 1]:
                top = [fraction(t["coefficient"]) for t in row["terms"] if t["hodge"] + t["flag"] == 2]
                self.assertEqual(len(top), 2)
                self.assertEqual(24 * fraction(row["native_integral"]), 2 * sum(top))

    def test_missing_zero_distribution(self):
        query, data, packet = map(json.loads, inputs("plane"))
        index = next(i for i, r in enumerate(data["loci"]) if r["status"] == "zero_insertion")
        data["loci"].pop(index)
        packet["loci"].pop(index)
        data["native_count"] -= 1
        data["counts"]["zero_insertion"] -= 1
        with self.assertRaisesRegex(ValueError, "wall or marking distribution"):
            validate(query, data, packet)

    def test_swapped_marks(self):
        for zero in (False, True):
            with self.subTest(zero=zero):
                query, data, packet = map(json.loads, inputs("strict-line"))
                row = next(r for r in packet["loci"] if r["marked_vertices"] == [0, 1]
                           and (fraction(r["insertion"]) == 0) == zero)
                row["marked_vertices"].reverse()
                with self.assertRaisesRegex(ValueError, "ordered markings"):
                    validate(query, data, packet)

    def test_unintegrated_bubble_term(self):
        query, data, packet = map(json.loads, inputs("plane"))
        row = next(r for r in packet["loci"] if r["marked_vertices"] == [0, 0] and fraction(r["insertion"]) != 0)
        negate(row["terms"][0]["coefficient"])
        with self.assertRaisesRegex(ValueError, "smoothing coefficient"):
            validate(query, data, packet)

    def test_wrong_split_sign(self):
        query, data, packet = map(json.loads, inputs("exceptional"))
        row = next(r for r in packet["loci"] if r["marked_vertices"] == [0, 1])
        for term in row["terms"]:
            negate(term["coefficient"])
        negate(row["native_integral"])
        with self.assertRaisesRegex(ValueError, "smoothing coefficient"):
            validate(query, data, packet)

    def test_wrong_integral(self):
        for total in (False, True):
            with self.subTest(total=total):
                query, data, packet = map(json.loads, inputs("exceptional"))
                row = next(r for r in packet["loci"] if r["marked_vertices"] == [1, 1])
                negate((packet if total else row)["native_integral"])
                with self.assertRaisesRegex(ValueError, "total integral" if total else "locus integral"):
                    validate(query, data, packet)

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Set GKM_PRODUCER under Sage Python")
    def test_live_export(self):
        for name in CASES:
            folder = ROOT / name
            with self.subTest(name=name):
                for script, arguments, output in ((native, [], "inventory.json"),
                                                 (exporter, [folder / "inventory.json"], "classes.json")):
                    subprocess.run([sys.executable, "-B", script.__file__, folder / "query.json", *arguments,
                                    "--producer", os.environ["GKM_PRODUCER"], "--output", folder / output,
                                    "--check"], check=True)


class EllipticPairReplay(unittest.TestCase):
    def test_pinned_replay(self):
        from gkm_elliptic_pair_replay import replay

        for name, (pin, count, _, _, value) in CASES.items():
            with self.subTest(name=name):
                query, inventory, packet = inputs(name)
                receipt = replay(query, inventory, packet, expected_sha256=pin,
                                 expected_packet_sha256=PACKET_PINS[name])
                self.assertEqual(receipt["packet_sha256"], PACKET_PINS[name])
                self.assertEqual(receipt["status"], "kernel_checked")
                self.assertEqual(receipt["query"], json.loads(query))
                self.assertEqual(receipt["inventory_sha256"], pin)
                self.assertEqual(receipt["native_count"], count)
                self.assertEqual(receipt["native_integral"], json.loads(packet)["native_integral"])
                self.assertEqual(receipt["ordinary_value"], [value.numerator, value.denominator])
                self.assertGreaterEqual(receipt["audited_theorems"], len(receipt["theorems"]))
                for theorem in ("single_cover_support", "covers_fixed_graph", "incidence_order",
                                "cover_permutation", "packet_binding", "canonical_inventory",
                                "hodge_inventory", "calibrated_inventory", "geometric_inventory", "packet_inventory",
                                "integrate_inventory", "ordinary_native", "ordinary_inventory"):
                    self.assertIn(theorem, receipt["theorems"])

    def test_removable_denominator(self):
        from gkm_elliptic_pair_replay import replay

        query, inventory, packet = inputs("exceptional")
        data = json.loads(packet)
        submitted = {"numerator": [[[1, 0], [-1, 12]]], "denominator": [[[1, 0], [1, 1]]]}
        data["native_integral"] = submitted
        receipt = replay(query, inventory, json.dumps(data).encode(), expected_sha256=CASES["exceptional"][0])
        self.assertEqual(receipt["native_integral"], submitted)
        self.assertEqual(receipt["ordinary_value"], [-1, 12])

    def test_changed_packet_digest(self):
        from gkm_elliptic_pair_replay import replay

        query, inventory, packet = inputs("exceptional")
        with self.assertRaisesRegex(ValueError, "Wrong class packet digest"):
            replay(query, inventory, packet + b" ", expected_packet_sha256=PACKET_PINS["exceptional"])

    def test_changed_inventory_digest(self):
        from gkm_elliptic_pair_replay import replay

        query, inventory, packet = inputs("exceptional")
        with self.assertRaises(ValueError):
            replay(query, inventory + b" ", packet, expected_sha256=CASES["exceptional"][0])


if __name__ == "__main__":
    unittest.main()

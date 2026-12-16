"""Exercise the native rational exchange, geometric pushforwards and offline comparison."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from export_gkm_inputs import digest
import gkm_locus_inventory as native
import gkm_rational_inventory as inventory
import gkm_rational_locus_class as locus
import gkm_rational_locus_replay as kernel


ROOT = native.FRAME.parent
CASES = ROOT / "gkm-locus-inventory"
LOCI = ROOT / "gkm-rational-loci"
TRIPLES = {
    "plane-triple": ("0e571edadb747ab6768cccd647e40b9550e929742851aa237deafbb193d73bfa", 24, 3, 1),
    "exceptional-triple": ("a3a985edf17c6bed6bb8199f2dcd7039b48ecdcdc181df238c5bea5da6e95bd3", 8, 8, -1),
    "marked-tail": ("b4a017abccb8d9c845bb9831550df79e85e920565675c102dc1a34e47e7af258", 8, 1, 1),
    "unmarked-tail": ("db41931af14a26366cd129df5f32adf26eb6c3128b6b289d8febe175648c68a9", 8, 1, 1),
}


def inputs(name):
    root = CASES / name
    return (root / "query.json").read_bytes(), (root / "inventory.json").read_bytes(), root / "classes"


class RationalInventory(unittest.TestCase):
    def test_exact_native_support(self):
        for name, (pin, total, active, _) in TRIPLES.items():
            query, raw, folder = inputs(name)
            with self.subTest(name=name):
                self.assertEqual(hashlib.sha256(raw).hexdigest(), pin)
                _, report = inventory.coverage(json.loads(query), json.loads(raw))
                self.assertEqual(report["native_count"], total)
                self.assertTrue(report["complete_relative_to_native_enumeration"])
                self.assertEqual(report["counts"]["supported_candidate"], active)
                self.assertEqual(report["counts"]["zero_insertion"], total - active)
                for row in report["loci"]:
                    if row["status"] == "supported_candidate":
                        packet = json.loads((folder / (row["id"] + ".json")).read_bytes())
                        kernel.validate(row["request"], packet)

    def test_pinned_replay(self):
        for name, (pin, _, _, _) in TRIPLES.items():
            with self.subTest(name=name):
                receipt = inventory.replay(*inputs(name), expected_sha256=pin, require_complete=True)
                self.assertEqual(receipt["class"], "recordedClass")
                self.assertTrue({"semisimple_inventory", "ordinary_inventory", "primitive_request",
                                 "single_cover_support", "covers_fixed_graph"}
                                <= set(receipt["inventory_theorems"]))

    def test_omitted_vanishing_distribution(self):
        query, raw, folder = inputs("marked-tail")
        data = json.loads(raw)
        row = next(row for row in data["loci"] if row["status"] == "zero_insertion")
        data["loci"].remove(row)
        data["native_count"] -= 1
        data["counts"]["zero_insertion"] -= 1
        # The surviving class and all scalar comparisons are unchanged. The
        # independent enumeration must still reject a self-consistent omission.
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            inventory.replay(query, json.dumps(data).encode(), folder, require_complete=True)

    def test_empty_class(self):
        # The strict transform misses the fixed point supporting the chosen point lift.
        query, raw, folder = inputs("marked-tail")
        q, data = json.loads(query), json.loads(raw)
        q["insertions"] = [["pt", 0]] * 3
        data["query"] = q
        for row in data["loci"]:
            row["request"].update(q)
            row.update(native.classify(row["request"], [1, 2, 3]))
        data["counts"].update(zero_insertion=8, uncovered=0)
        data["complete_relative_to_native_enumeration"] = True
        receipt = inventory.replay(json.dumps(q).encode(), json.dumps(data).encode(), folder,
                                   require_complete=True)
        self.assertEqual(receipt["counts"]["supported_candidate"], 0)
        self.assertIn("semisimple_inventory", receipt["inventory_theorems"])

    def test_unsupported_geometry_and_stable_vertex_degree(self):
        query, raw, classes = inputs("marked-tail")
        for mode in ("elliptic", "dimension"):
            q, data = json.loads(query), json.loads(raw)
            if mode == "elliptic":
                q["genus"] = 1
            else:
                q["insertions"][1][1] = 1
            data["query"] = q
            for row in data["loci"]:
                req = row["request"]
                req.update(q)
                if mode == "elliptic":
                    req["vertices"][0]["genus"] = 1
                row.update(native.classify(req, row["zero_marks"]))
                row["id"] = digest({k: req[k] for k in ("target", "edges", "vertices")})
            data["loci"].sort(key=lambda r: r["id"])
            _, report = inventory.coverage(q, data)
            if mode == "elliptic":
                self.assertEqual(report["counts"]["uncovered"], 1)
                with self.assertRaisesRegex(ValueError, "uncovered geometry"):
                    inventory.replay(json.dumps(q).encode(), json.dumps(data).encode(), classes,
                                     require_complete=True)
            else:
                self.assertEqual(report["counts"]["zero_vertex_degree"], 1)
                self.assertEqual(report["counts"]["supported_candidate"], 0)

    def test_missing_or_crossed_packet(self):
        query, data, folder = inputs("marked-tail")
        with tempfile.TemporaryDirectory() as tmp:
            held = Path(tmp)
            with self.assertRaisesRegex(ValueError, "Missing rational"):
                inventory.replay(query, data, held)
            other = next(inputs("unmarked-tail")[2].glob("*.json"))
            (held / next(folder.glob("*.json")).name).write_bytes(other.read_bytes())
            with self.assertRaisesRegex(ValueError, "Separate request"):
                inventory.replay(query, data, held)

    def test_contracted_incidence_is_bound(self):
        packet = json.loads((LOCI / "mixed-tails.json").read_bytes())
        data = packet["contraction"]
        self.assertEqual(data["vertex_types"], ["stable", "bivalent", "marked_end", "unmarked_end"])
        self.assertEqual(data["auxiliary"], [4])
        for key in ("paths", "stable_flag_labels", "auxiliary"):
            altered = copy.deepcopy(packet)
            altered["contraction"][key][0] = 0
            with self.assertRaisesRegex(ValueError, "contracting"):
                kernel.validate(packet["request"], altered)

    def test_wrong_tip_weight_and_missing_lower_class(self):
        request = (LOCI / "mixed-tails-request.json").read_bytes()
        for kind in ("tip", "lower"):
            packet = json.loads((LOCI / "mixed-tails.json").read_bytes())
            if kind == "tip":
                packet["factors"]["unstable_numerators"][2]["numerator"][0][1][0] *= -1
            else:
                self.assertEqual(packet["terms"].pop(0)["codimension"], 0)
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "Lean rejected"):
                kernel.replay(request, json.dumps(packet).encode())

    def test_cycle_and_contracted_paths(self):
        for name in ("parallel-cycle", "mixed-tails"):
            result = kernel.replay((LOCI / (name + "-request.json")).read_bytes(),
                                   (LOCI / (name + ".json")).read_bytes())
            self.assertIn("stabilizedValue_pairing", result["theorems"])
            self.assertEqual("integrate_stabilizedValue" in result["theorems"], name == "mixed-tails")

    @unittest.skipUnless(importlib.util.find_spec("sage"), "Run with the pinned Sage environment")
    def test_admcycles_pushforward(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = {key: str(Path(tmp) / key) for key in
                   ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")}
            for path in env.values():
                Path(path).mkdir()
            (Path(env["DOT_SAGE"]) / "admcycles").mkdir()
            with patch.dict(os.environ, env):
                from sage.all import PolynomialRing, QQ
                from admcycles.admcycles import set_online_lookup, set_online_lookup_default
                set_online_lookup(False)
                set_online_lookup_default(False)
                field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
                for name, (_, _, _, value) in TRIPLES.items():
                    total = field.zero()
                    for path in inputs(name)[2].glob("*.json"):
                        packet = json.loads(path.read_bytes())
                        terms = list(locus.stabilized_terms(packet))
                        integral = sum((c * a.evaluate() for c, a in terms), field.zero())
                        self.assertEqual(integral, locus.field_value(field, packet["native_integral"]))
                        total += integral
                    self.assertEqual(total, value, name)


if __name__ == "__main__":
    unittest.main()

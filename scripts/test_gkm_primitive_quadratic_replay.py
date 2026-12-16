"""Regression tests for the quadratic jet and the submitted two-marked packet."""

import json
import os
from pathlib import Path
import tempfile
import unittest

import gkm_primitive_quadratic_replay as replay


ROOT = replay.quadratic.DIRECTORY
PAIRS = ROOT / "gkm-elliptic-pairs"
CASES = (("X0", "plane", [0, 1]), ("X1", "both", [1, 12]), ("X1", "exceptional", [-1, 12]),
         ("X1", "power5", [0, 1]), ("X2", "strict-line", [-1, 12]))


class QuadraticReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = {t: (ROOT / "gkm-primitive-quadratic" / (t + ".json")).read_bytes()
                   for t in replay.quadratic.ENERGY}

    def test_calibration_only(self):
        for t, raw in self.raw.items():
            with self.subTest(t=t):
                source, audits, receipt = replay.prepare(t, raw, expected_sha256=replay.sha(raw))
                self.assertEqual(receipt["geometric_comparison"], "required")
                self.assertNotIn("status", receipt)
                self.assertIn("native_resolvent", audits[0][1])
                self.assertIn("native_pair_operations", audits[0][1])
                self.assertIn("native_pair_class", audits[0][1])
                self.assertIn("native_pair_class_integral", audits[0][1])
                full = source.split("theorem native_pair_class ", 1)[1].split(" := by", 1)[0]
                self.assertIn("EllipticPairHodge.packetDescendantClass X frameCertified certified", full)
                self.assertIn("EllipticPairHodge.classValue X", full)
                self.assertIn("(detect :", full)
                self.assertNotIn("(hprimary :", full)
                self.assertIn("native_flat_tensor", audits[0][1])
                for name in ("native_unit_normalization", "native_unit_le_two"):
                    self.assertIn(name, audits[0][1])
                    unit = source.split(f"theorem {name} ", 1)[1].split(" := by", 1)[0]
                    self.assertIn("Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1", unit)
                    if name == "native_unit_normalization":
                        self.assertIn("if b = 0 then", unit)
                        self.assertIn(".flatPairing.form (a 0) (a 1)", unit)
                    else:
                        self.assertIn("StableArity.dimension g (Option S) ≤ 2", unit)
                        self.assertIn("C.forget g S s", unit)
                        self.assertEqual(unit.count("frameCertified.flatTensor certified b hb"), 2)
                self.assertIn("native_window", audits[0][1])
                window = source.split("theorem native_window ", 1)[1].split(" := by", 1)[0]
                self.assertIn("CurveClassWindow.Laws (D := D) (E := PrimitiveNovikovWindow.bound X) (C := C) 2", window)
                self.assertIn("(EquivariantCalibrationReplay.accepted X).flatPairing", window)
                self.assertIn("Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1", window)
                self.assertIn("frameCertified.flatTensor certified b hb g (Z g S)", window)
                self.assertIn("native_separating", audits[0][1])
                for name in ("native_elliptic_tail", "native_five_point", "native_separating_le_two"):
                    self.assertIn(name, audits[0][1])
                    statement = source.split(f"theorem {name} ", 1)[1].split(" := by", 1)[0]
                    self.assertIn(".flatPairing.pairContractTarget", statement)
                    self.assertIn("D.splittings b", statement)
                    self.assertIn("C.separating", statement)
                    self.assertEqual(statement.count("frameCertified.flatTensor certified"), 3)
                self.assertIn("native_handle", audits[0][1])
                handle = source.split("theorem native_handle ", 1)[1].split(" := by", 1)[0]
                self.assertIn(".flatPairing.selfContractTarget", handle)
                self.assertIn("C.nonseparating", handle)
                self.assertEqual(handle.count("frameCertified.flatTensor certified b hb"), 2)
                self.assertIn("native_loop_two", audits[0][1])
                self.assertNotIn("submitted_pair", source)

    def test_conditional_claims(self):
        for t, name, value in CASES:
            with self.subTest(case=name):
                source, audits, info = replay.prepare(t, self.raw[t], directory=PAIRS / name)
                self.assertEqual(info["ordinary_value"], value)
                self.assertIn(info["query"]["class"], info["classes"])
                self.assertIn("submitted_pair", audits[0][1])
                self.assertIn("submitted_pair_class", audits[0][1])
                self.assertTrue(info["class_comparison_requires_top_detection"])
                exact = source.split("theorem submitted_pair_class ", 1)[1].split(" :=\n", 1)[0]
                self.assertIn("EllipticPairHodge.packetDescendantClass X frameCertified certified", exact)
                self.assertIn(f"{audits[1][0]}.recordedClass G.forget G.sep G.irr G.psi", exact)
                self.assertIn("(detect :", exact)
                self.assertNotIn("(hprimary :", exact)
                self.assertNotIn("stableDescendant", exact)
                labels = json.loads(self.raw[t])["request"]["surface_basis"]
                (left, a), (right, b) = info["query"]["insertions"]
                j, l = labels.index(left), labels.index(right)
                d = info["query"]["class"].index(1)
                self.assertIn(f"(curve X (⟨{d}, by decide⟩ : Fin (count X)))", exact)
                self.assertIn(f"{a} {b} (Pi.single {j} 1) (Pi.single {l} 1) =", exact)
                self.assertIn("ordinary_inventory", audits[1][1])
                claim = source.split("theorem submitted_pair ", 1)[1]
                self.assertNotIn("(hprimary :", claim)
                self.assertFalse(info["primary_comparison"])
                self.assertEqual(info["divisor_realization"], name == "both")
                self.assertEqual("(hreal :" in claim, name == "both")
                self.assertNotIn("(hbare :", claim)
                self.assertFalse(info["classical_bare_integral"])
                top = name != "both"
                self.assertEqual(info["codimension_two_operations"], top)
                self.assertEqual("EllipticPairTopVolumes.Operations G" in claim, top)
                self.assertEqual("native_pair_operations" in claim, top)
                self.assertIn("stableDescendant", claim)
                self.assertIn("Specializes result", claim)

    def test_target_and_energy(self):
        with self.assertRaisesRegex(ValueError, "different targets"):
            replay.prepare("X1", self.raw["X1"], directory=PAIRS / "plane")
        with self.assertRaisesRegex(ValueError, "energy bound"):
            replay.prepare("X1", self.raw["X1"], directory=PAIRS / "ruling")

    def test_pins(self):
        for pin in ("expected_sha256", "inventory_sha256", "classes_sha256"):
            with self.subTest(pin=pin), self.assertRaisesRegex(ValueError, "digest"):
                replay.prepare("X1", self.raw["X1"], directory=PAIRS / "both", **{pin: "0"*64})
        with self.assertRaisesRegex(ValueError, "Missing pair"):
            replay.prepare("X1", self.raw["X1"], inventory_sha256="0"*64)

    def test_changed_claim_and_class(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for name in ("inventory.json", "query.json", "classes.json"):
                (d / name).write_bytes((PAIRS / "both" / name).read_bytes())
            query = json.loads((d / "query.json").read_bytes())
            query["insertions"].reverse()
            (d / "query.json").write_text(json.dumps(query))
            with self.assertRaises(ValueError):
                replay.prepare("X1", self.raw["X1"], directory=d)
            (d / "query.json").write_bytes((PAIRS / "both" / "query.json").read_bytes())
            data = json.loads((d / "classes.json").read_bytes())
            row = next(row for row in data["loci"] if row["terms"])
            row["terms"].pop()
            (d / "classes.json").write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "monomial table"):
                replay.prepare("X1", self.raw["X1"], directory=d)

    @unittest.skipUnless(os.environ.get("GKM_QUADRATIC_LEAN") == "1", "Enable full Lean replays")
    def test_kernel_replay(self):
        for t, name, value in CASES:
            with self.subTest(case=name):
                result = replay.replay(t, self.raw[t], directory=PAIRS / name)
                self.assertEqual(result["status"], "kernel_checked")
                self.assertEqual(result["ordinary_value"], value)


if __name__ == "__main__":
    unittest.main()

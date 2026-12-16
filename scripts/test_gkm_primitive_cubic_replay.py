"""Regression checks for the first-window cubic certificate and its replay scope."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gkm_primitive_cubic_replay as replay
from test_gkm_primitive_cubic import PINS


class CubicReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = {t: replay.cubic.serialized(replay.cubic.calibration(t)) for t in PINS}

    def test_complete_window_and_comparison_scope(self):
        for target, raw in self.raw.items():
            with self.subTest(target=target):
                source, audits, receipt = replay.prepare(target, raw, expected_sha256=PINS[target])
                self.assertNotIn("status", receipt)
                self.assertEqual(receipt["order"], 3)
                self.assertEqual(receipt["geometric_comparison"], "required")
                self.assertEqual(receipt["provenance"]["proof_status"], "candidate_data")
                (owner, names), = audits
                self.assertEqual(receipt["namespace"], owner)
                self.assertEqual(len(set(names)), len(names))
                for name in names:
                    self.assertEqual(source.count(f"#print axioms {owner}.{name}\n"), 1)
                for name in ("native_loop", "native_loop_two", "native_loop_three", "native_translation",
                             "native_forward", "native_backward", "native_eta", "native_unit",
                             "native_cubic_transport", "native_cubic_connection",
                             "native_cubic_moment", "native_genusTwoHodge", "surfaceGenusTwoSewing"):
                    self.assertIn(name, names)
                self.assertNotIn("native_surfaceClass", names)
                self.assertIn("PrimitiveNovikovWindow.certified_three X", source)
                self.assertIn("PrimitiveNovikovWindow.translation_four_sum X", source)
                self.assertIn("cubic_zero_explicit X", source)
                for curve in receipt["classes"][1:]:
                    self.assertIn(f"cubic_from_lower X ({curve.index(1)} : Fin", source)
                moment = source.split("theorem native_cubic_moment", 1)[1].split("\n\n", 1)[0]
                self.assertIn("R 3 i j (PrimitiveNovikovWindow.curve X d)", moment)
                self.assertIn("PrimitiveCubicResponse.variation_iff X ev h Y hY hQ", moment)
                self.assertNotIn("Equation X Y W", moment)
                comparison = source.split("theorem native_genusTwoHodge", 1)[1].split("\n\n", 1)[0]
                self.assertIn("B : UnmarkedGenusTwo.Geometry G", comparison)
                specialization = (
                    "PrimitiveNovikovWindow.imported_genusTwoHodge X frameCertified certified member0 "
                    "(fun i ↦ native_inverseNorm i 0 member0) "
                    "(fun k hk i j ↦ native_loop k hk i j 0 member0) B a"
                )
                self.assertTrue(" ".join(comparison.split()).endswith(
                    f"type_of% ({specialization}) := {specialization}"))
                self.assertIn("PrimitiveCubicConnection.unique X Y hY hQ W hW", source)
                self.assertIn("PrimitiveCubicTransport.cubic X (PrimitiveNovikovWindow.direction X d)", source)

    def test_digest_and_scope(self):
        with self.assertRaisesRegex(ValueError, "digest"):
            replay.prepare("X1", self.raw["X1"], expected_sha256=PINS["X0"])
        with self.assertRaisesRegex(ValueError, "cubic reconstruction"):
            replay.prepare("X2", self.raw["X1"])
        lower = replay.cubic.DIRECTORY / "gkm-primitive-quadratic" / "X0.json"
        with self.assertRaisesRegex(ValueError, "cubic reconstruction"):
            replay.prepare("X0", lower.read_bytes())

    def test_cli_preserves_the_calibration(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "calibration.json"
            path.write_bytes(self.raw["X0"])
            result = subprocess.run([sys.executable, "-B", replay.__file__, str(path), "--target", "X0",
                                     "--lean-output", str(path)], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("distinct calibration", result.stderr)
            self.assertEqual(path.read_bytes(), self.raw["X0"])

    @unittest.skipUnless(os.environ.get("GKM_CUBIC_LEAN") == "1", "Enable full Lean replays")
    def test_kernel_replay(self):
        for target, raw in self.raw.items():
            with self.subTest(target=target):
                result = replay.replay(target, raw, expected_sha256=PINS[target])
                self.assertEqual(result["status"], "kernel_checked")
                self.assertEqual(result["geometric_comparison"], "required")
                self.assertIn("native_genusTwoHodge", result["theorems"][result["namespace"]])


if __name__ == "__main__":
    unittest.main()

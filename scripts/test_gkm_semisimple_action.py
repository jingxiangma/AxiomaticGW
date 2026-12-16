"""Round trips and coherent wrong-action tests for the GKM finite calibration exchange."""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gkm_semisimple_action as jet

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/gkm_semisimple_action.py"


def external():
    """exp(zA) to order two, for a non-diagonal metric-self-adjoint A."""
    frame, _ = jet.frame_request("X0")
    e, f, _ = map(jet.RF.from_json, frame["euler"])
    z, one = jet.RF.constant(0), jet.RF.constant(1)
    h = Fraction(1, 2)*e*f
    mats = [[[one,z,z],[z,one,z],[z,z,one]], [[z,e,z],[f,z,z],[z,z,z]],
            [[h,z,z],[z,h,z],[z,z,z]]]
    ts = [[z,z,z], [z,z,z], [e,f,z], [-1*h,-1*h,z]]
    return {"r_matrix": [[[jet.encode(v) for v in row] for row in m] for m in mats],
            "translation": [[jet.encode(v) for v in row] for row in ts]}


def encoded(data):
    return json.dumps(data, sort_keys=True).encode()


class ActionExchange(unittest.TestCase):
    def test_constant_and_bernoulli_coefficients(self):
        for target in ("X0", "X1", "X2"):
            report = jet.packet(target, 0)
            self.assertEqual(len(jet.check(encoded(report), target, 0)["translation"]), 2)
        report = jet.packet("X0", 3)
        jet.check(encoded(report), "X0", 3)
        # At point zero the characters are x,y. Specialize to (1,2):
        # the Bernoulli logarithm has linear term -1/8 and cubic term 1/320.
        def eval_poly(p):
            return sum(q*2**j for (i,j), q in p.items())
        def at_weights(raw):
            v = jet.RF.from_json(raw)
            return eval_poly(v.numerator) / eval_poly(v.denominator)
        self.assertEqual([at_weights(r[0][0]) for r in report["r_matrix"]],
                         [1, Fraction(-1, 8), Fraction(1, 128), Fraction(43, 15360)])
        self.assertEqual(at_weights(report["translation"][3][0]), Fraction(-1, 128))

    def test_weighted_nondiagonal_calibration(self):
        original = external()
        report = jet.packet("X0", 2, encoded(original))
        jet.check(encoded(report), "X0", 2, encoded(original))
        # Match the first flat-unit row sum after exchanging the two off-diagonal
        # entries. The unweighted symmetry would miss the metric error.
        wrong = deepcopy(original)
        m = wrong["r_matrix"][1]
        m[0][1], m[1][0] = m[1][0], m[0][1]
        wrong["translation"][2][:2] = [m[0][1], m[1][0]]
        with self.assertRaisesRegex(ValueError, "Symplectic coefficient"):
            jet.check(encoded(jet.packet("X0", 2, encoded(wrong))), "X0", 2, encoded(wrong))
        wrong = deepcopy(original)
        wrong["translation"][3][0] = jet.encode(jet.RF.constant(0))
        with self.assertRaisesRegex(ValueError, "Flat-unit coefficient"):
            jet.check(encoded(jet.packet("X0", 2, encoded(wrong))), "X0", 2, encoded(wrong))

    def test_source_and_order_held_independently(self):
        report = jet.packet("X0", 2)
        swapped = deepcopy(report)
        swapped["points"].reverse()
        with self.assertRaisesRegex(ValueError, "points"):
            jet.check(encoded(swapped), "X0", 2)
        with self.assertRaisesRegex(ValueError, "order"):
            jet.check(encoded(report), "X0", 1)
        # Same Euler algebra, different valid symplectic calibration on both sides.
        original = external()
        forged = {**report, **original}
        with self.assertRaisesRegex(ValueError, "independently requested"):
            jet.check(encoded(forged), "X0", 2)
        submitted = jet.packet("X0", 2, encoded(original))
        with self.assertRaisesRegex(ValueError, "provenance"):
            jet.check(encoded(submitted), "X0", 2, encoded(original) + b" ")
        wrong = deepcopy(report)
        wrong["euler"][0]["denominator_nonzero_term"] = [[0,0],[2,1]]
        with self.assertRaisesRegex(ValueError, "witness"):
            jet.check(encoded(wrong), "X0", 2)

    def test_offline_public_replay(self):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            calibration, report, cert = [folder / p for p in ("action.json", "report.json", "Jet.lean")]
            calibration.write_bytes(encoded(external()))
            common = ["--target", "X0", "--order", "2", "--calibration", str(calibration)]
            cmd = [sys.executable, "-B", str(SCRIPT)]
            subprocess.run(cmd + ["export", *common, "--output", str(report)], check=True, capture_output=True)
            run = subprocess.run(cmd + ["replay", str(report), *common, "--output", str(cert)],
                                 cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("GiventalJet.Certified 2", cert.read_text())
            self.assertTrue(json.loads(run.stdout)["source_binding"].endswith(".source_binding"))
            self.assertTrue(json.loads(run.stdout)["theorem"].endswith(".certified"))
            self.assertNotIn("class_theory", json.loads(run.stdout))
            self.assertTrue(json.loads(run.stdout)["class_expression"].endswith(".classExpression"))
            self.assertIn("StableArity.dimension g S ≤ 2", cert.read_text())
            self.assertNotIn("HodgeCohFT", cert.read_text())
            # Independently exercise the kernel boundary, bypassing Python preflight.
            false_packet = json.loads(report.read_bytes())
            false_packet["translation"][3][0] = jet.encode(jet.RF.constant(0))
            bad = folder / "Altered.lean"
            bad.write_text(jet.lean_source(false_packet, calibration.read_bytes())[0])
            result = subprocess.run(["lake", "env", "lean", "--threads=1", str(bad)],
                                    cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("unsolved goals", result.stdout)
            self.assertIn("sorryAx", result.stdout)

    def test_native_hodge_signed_tangents(self):
        # Reversing both weights at a projector preserves its Euler factor.
        # At R-order zero it even preserves the entire jet and the two finite laws.
        report = jet.packet("X0", 0)
        self.assertEqual(report["calibration_source"]["tangent_characters"][0], [[0, 1], [1, 0]])
        self.assertEqual(report["calibration_source"]["fan_to_native"][0], [1, 0])
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            packet, proof = folder / "native.json", folder / "Accepted.lean"
            packet.write_bytes(encoded(report))
            run = subprocess.run([sys.executable, "-B", str(SCRIPT), "replay", str(packet),
                                  "--target", "X0", "--order", "0", "--output", str(proof)],
                                 cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            answer = json.loads(run.stdout)
            self.assertTrue(answer["in_surface_basis"].endswith(".inSurfaceBasis"))
            self.assertTrue(answer["canonical_jet"].endswith(".canonicalJet"))
            self.assertTrue(answer["graph_eq_classical"].endswith(".graph_eq_classical"))
            self.assertEqual(answer["classical_matrix_order"], 0)
            self.assertIn("HodgeCohFT.theory H tangentUnit", proof.read_text())
            report["calibration_source"]["tangent_characters"][0] = [[0, -1], [-1, 0]]
            with self.assertRaisesRegex(ValueError, "calibration_source"):
                jet.check(encoded(report), "X0", 0)
            altered = folder / "FalseCharacters.lean"
            source, namespace = jet.lean_source(report)  # bypass Python, challenge Lean directly
            altered.write_text(source)
            result = subprocess.run(["lake", "env", "lean", "--threads=1", str(altered)], cwd=ROOT,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertRegex(result.stdout, rf"'{namespace}\.weights_match' depends on axioms:\s*\[[^\]]*sorryAx")

    def test_native_cubic_binding(self):
        # A change to the first free cubic, together with its induced translation, is
        # a valid finite action. Only comparison with the specified toric loop detects it.
        report = jet.packet("X0", 3)
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            packet, proof = folder / "native.json", folder / "NativeCubic.lean"
            packet.write_bytes(encoded(report))
            result = subprocess.run([sys.executable, "-B", str(SCRIPT), "replay", str(packet),
                                     "--target", "X0", "--order", "3", "--output", str(proof)],
                                    cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            answer = json.loads(result.stdout)
            self.assertEqual((answer["classical_matrix_order"], answer["classical_translation_order"]), (3, 4))

            new_cubic = jet.RF.from_json(report["r_matrix"][3][0][0]) + jet.RF.constant(1)
            report["r_matrix"][3][0][0] = jet.encode(new_cubic)
            report["translation"][4][0] = jet.encode(new_cubic)
            with self.assertRaisesRegex(ValueError, "differs from independently requested calibration"):
                jet.check(encoded(report), "X0", 3)
            # The independent external-calibration route accepts all finite laws of this jet.
            submitted = encoded({key: report[key] for key in ("r_matrix", "translation")})
            jet.check(encoded(jet.packet("X0", 3, submitted)), "X0", 3, submitted)
            # Exercise the native certificate emitter without Python preflight.
            source, namespace = jet.lean_source(report)
            bad = folder / "WrongCubic.lean"
            bad.write_text(source)
            checked = subprocess.run(["lake", "env", "lean", "--threads=1", str(bad)],
                                     cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(checked.returncode, 0)
            self.assertRegex(checked.stdout, rf"'{namespace}\.classical_matrix' depends on axioms:\s*\[[^\]]*sorryAx")

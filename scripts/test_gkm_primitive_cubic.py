"""Offline checks of the normalized cubic candidate in all primitive windows."""

from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import check_gkm_inputs as codec
import gkm_blowup_primitive_calibration as blowup
import gkm_novikov_action as exchange
import gkm_plane_primitive_calibration as plane
import gkm_primitive_cubic as cubic
import gkm_semisimple_action as jet


PINS = {"X0": "9d53ec94f62f54e574a804805667b4327d1e645375c1203fcfc90d7c11a9aec6",
        "X1": "d2e8fd65c3a3d73361ecefc3e0d5edf64707343e93de001fbadfa2265657b30f",
        "X2": "b344a15dc2979f49f9528a7f08ce997b614e72dd5f8c795a3c50c5cc6966e43c"}


class PrimitiveCubic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = {target: cubic.calibration(target) for target in PINS}

    def test_pinned_lower_window_and_exact_packet_laws(self):
        for target, source in self.sources.items():
            with self.subTest(target=target):
                raw = cubic.serialized(source)
                self.assertEqual(jet.sha(raw), PINS[target])
                packet = cubic.check_native(target, raw)
                self.assertEqual(packet["calibration_source"]["sha256"], PINS[target])
                self.assertEqual(packet["request"]["order"], 3)
                lower = (cubic.DIRECTORY / "gkm-primitive-quadratic" / (target + ".json")).read_bytes()
                provenance = source["provenance"]
                self.assertEqual(provenance["proof_status"], "candidate_data")
                self.assertEqual(provenance["geometric_comparison"], "required")
                self.assertEqual(provenance["pure_cubic_diagonal"], "zero_conditional_on_normalized_moving_qde")
                self.assertEqual(provenance["quadratic_source_sha256"], jet.sha(lower))
                old = jet.decode(lower)
                self.assertEqual(provenance["archives_sha256"], old["provenance"]["archives_sha256"])
                self.assertEqual(source["request"], {**old["request"], "order": 3})
                self.assertEqual([{**r, "r_matrix": r["r_matrix"][:3], "translation": r["translation"][:4]}
                                  for r in source["rows"]], old["rows"])

    def test_native_two_point_resolvent_and_signed_unit(self):
        # Raise in the native flat frame first, independently of the adapter's
        # use of the lower R_1 matrix. The order of the mixed factors matters.
        two_point = jet.decode((cubic.DIRECTORY / plane.EVIDENCE["two_point"]).read_bytes())["cases"]
        for target, source in self.sources.items():
            frame, _ = jet.frame_request(target)
            size = len(frame["basis"])
            p = codec.matrix(frame["basis_to_fixedpoint"], size)
            q = codec.matrix(frame["fixedpoint_to_basis"], size)
            chi = [sum(map(codec.character, pair)) for pair in frame["tangent_characters"]]
            c1 = [(-1)*v / (12*jet.RF.from_json(e)) for v, e in zip(chi, frame["euler"])]
            c2 = [v*v/2 for v in c1]
            classical, unit = jet.read_jet(source["rows"][0], size, 3)
            for i, pair in enumerate(frame["tangent_characters"]):
                log3 = sum(jet.RF.constant(1) / jet.power(codec.character(w), 3) for w in pair) / 360
                c3 = jet.power(c1[i], 3) / 6 + log3
                self.assertEqual(classical[3][i], [c3 if j == i else 0 for j in range(size)])
                self.assertEqual(unit[4][i], c3)
            for row in source["rows"][1:]:
                with self.subTest(target=target, curve=row["class"]):
                    native, = (v for v in two_point if v["target"] == target and v["class"] == row["class"])
                    operator = [[plane.native_scalar(value) for value in line]
                                for line in native["operator_equivariant"]]
                    raised = blowup.matmul(p, blowup.matmul(operator, q))
                    r, t = jet.read_jet(row, size, 3)
                    self.assertTrue(any(v != 0 for line in r[3] for v in line))
                    self.assertTrue(any(v != 0 for v in t[4]))
                    for i in range(size):
                        self.assertEqual(r[3][i][i], 0)
                        unit = cubic.ZERO
                        for j in range(size):
                            if i == j:
                                continue
                            gap = (chi[i] + (-1)*chi[j]) / native["energy"]
                            pure = (-1)*raised[i][j] / jet.power(gap, 4)
                            self.assertEqual(r[3][i][j], pure*(1 + gap*c1[j] + gap*gap*c2[j]))
                            unit += pure*(1 + (-1)*gap*c1[i] + gap*gap*c2[i])
                        self.assertEqual(t[4][i], unit)

    def test_coherent_odd_diagonal_requires_normalization(self):
        # A diagonal perturbation at order three preserves the truncated
        # symplectic equation. Adjust T_4 by the same row sum to preserve the unit.
        for target, source in self.sources.items():
            with self.subTest(target=target):
                changed = deepcopy(source)
                row = changed["rows"][1]
                row["r_matrix"][3][0][0] = jet.encode(jet.RF.constant(1))
                row["translation"][4][0] = jet.encode(jet.RF.from_json(row["translation"][4][0]) + 1)
                raw = cubic.serialized(changed)
                energy = cubic.ENERGY[target]
                packet = cubic.serialized(exchange.packet(target, 3, energy, raw))
                exchange.check(packet, target, 3, energy, raw)
                with self.assertRaisesRegex(ValueError, "cubic reconstruction"):
                    cubic.check_native(target, raw)

    def test_cli_round_trip_and_provenance(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "X0.json"

            def run(action):
                return subprocess.run([sys.executable, "-B", cubic.__file__, action, str(path), "--target", "X0"],
                                      capture_output=True, text=True)

            for command in ("export", "check"):
                result = run(command)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(PINS["X0"], result.stdout)
                self.assertEqual(jet.sha(path.read_bytes()), PINS["X0"])
            changed = jet.decode(path.read_bytes())
            changed["provenance"]["geometric_comparison"] = "proved"
            path.write_bytes(cubic.serialized(changed))
            rejected = run("check")
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("cubic reconstruction", rejected.stderr)
            with self.assertRaisesRegex(ValueError, "pinned primitive evidence"):
                cubic.check_native("X0", path.read_bytes(), expected=changed)


if __name__ == "__main__":
    unittest.main()

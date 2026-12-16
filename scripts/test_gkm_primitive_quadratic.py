"""Regression tests of the primitive loop at order two over the exact character field."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

import check_gkm_inputs as codec
import gkm_blowup_primitive_calibration as blowup
import gkm_novikov_action as exchange
import gkm_plane_primitive_calibration as plane
import gkm_primitive_quadratic as quadratic
import gkm_semisimple_action as jet


ROOT = quadratic.DIRECTORY / "gkm-primitive-quadratic"
PINS = {"X0": "2f241941633b7d45184090a0aa1e2d8757d5836a2227745f1f169a290086e7e6",
        "X1": "540102b05a33edb50e18ed77c315fed80d3827962c319c4521970a17b47792c6",
        "X2": "704b579b6533bc71650b1c0c3999f04eb6a945d225d34df5910ca13edcfb9377"}
CLASSES = {"X0": [[0], [1]], "X1": [[0, 0], [1, 0]],
           "X2": [[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]]}


def generic_check(target, raw):
    """Check only the packet laws against the same submitted calibration."""
    energy = quadratic.ENERGY[target]
    packet = quadratic.serialized(exchange.packet(target, 2, energy, raw))
    return exchange.check(packet, target, 2, energy, raw)


class PrimitiveQuadratic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = {t: (ROOT / (t + ".json")).read_bytes() for t in PINS}
        cls.sources = {t: jet.decode(raw) for t, raw in cls.raw.items()}

    def test_archived_calibrations(self):
        for target, source in self.sources.items():
            with self.subTest(target=target):
                raw = self.raw[target]
                self.assertEqual(jet.sha(raw), PINS[target])
                self.assertEqual(raw, quadratic.serialized(quadratic.calibration(target)))
                packet = quadratic.check_native(target, raw)
                self.assertEqual(packet["schema_version"], 2)
                self.assertEqual(packet["proof_status"], "candidate_data")
                self.assertEqual(packet["calibration_source"]["sha256"], PINS[target])
                self.assertEqual(packet["request"]["classes"], CLASSES[target])
                self.assertEqual(packet["request"]["order"], 2)
                self.assertEqual(source["provenance"]["geometric_comparison"], "required")

    def test_agrees_through_linear_order(self):
        for target, source in self.sources.items():
            with self.subTest(target=target):
                first = plane.calibration() if target == "X0" else blowup.calibration(target)
                self.assertEqual(source["provenance"]["linear_source_sha256"], jet.sha(quadratic.serialized(first)))
                self.assertEqual(source["provenance"]["archives_sha256"], first["provenance"]["archives_sha256"])
                self.assertEqual(len(source["rows"]), len(first["rows"]))
                for row, lower in zip(source["rows"], first["rows"]):
                    self.assertEqual({**row, "r_matrix": row["r_matrix"][:2],
                                      "translation": row["translation"][:3]}, lower)

    def test_native_operator_and_bernoulli_product(self):
        # Independently use the already raised native operator. The exporter
        # instead lowers both indices first and raises the fixed node with e_i.
        two_point = jet.decode((quadratic.DIRECTORY / plane.EVIDENCE["two_point"]).read_bytes())["cases"]
        for target, source in self.sources.items():
            frame, _ = jet.frame_request(target)
            size = len(frame["basis"])
            indices = range(size)
            forward = codec.matrix(frame["basis_to_fixedpoint"], size)
            inverse = codec.matrix(frame["fixedpoint_to_basis"], size)
            chi = [sum(codec.character(w) for w in pair) for pair in frame["tangent_characters"]]
            euler = [jet.RF.from_json(e) for e in frame["euler"]]
            c = [(-1)*v / (12*e) for v, e in zip(chi, euler)]
            constant, *positive = source["rows"]
            r, t = jet.read_jet(constant, size, 2)
            for i in indices:
                self.assertEqual(t[2][i], c[i])
                self.assertEqual(t[3][i], (-1)*c[i]*c[i]/2)
                for j in indices:
                    self.assertEqual(r[1][i][j], c[i] if i == j else 0)
                    self.assertEqual(r[2][i][j], c[i]*c[i]/2 if i == j else 0)
            for row in positive:
                with self.subTest(target=target, curve=row["class"]):
                    native, = (v for v in two_point if v["target"] == target and v["class"] == row["class"])
                    self.assertEqual(native["basis"], frame["basis"])
                    operator = [[plane.native_scalar(value) for value in line]
                                for line in native["operator_equivariant"]]
                    raised = blowup.matmul(forward, blowup.matmul(operator, inverse))
                    r, t = jet.read_jet(row, size, 2)
                    self.assertTrue(any(v != 0 for line in r[2] for v in line))
                    self.assertTrue(any(v != 0 for v in t[3]))
                    for i in indices:
                        for j in indices:
                            if i == j:
                                self.assertEqual(r[1][i][j], 0)
                                self.assertEqual(r[2][i][j], 0)
                                continue
                            gap = (chi[i] + (-1)*chi[j]) / native["energy"]
                            self.assertNotEqual(gap, 0)
                            self.assertEqual(r[1][i][j], (-1)*raised[i][j]/(gap*gap))
                            self.assertEqual(r[2][i][j], (-1)*raised[i][j]/(gap*gap*gap) + r[1][i][j]*c[j])
                        # R T = z(R-I)1 at positive degree and order three.
                        self.assertEqual(t[3][i] + c[i]*t[2][i] + sum(v*w for v, w in zip(r[1][i], c)),
                                         sum(r[2][i]))

    def test_reverse_product_still_symplectic(self):
        for target, source in self.sources.items():
            with self.subTest(target=target):
                other = deepcopy(source)
                size = other["request"]["state_rank"]
                c = jet.read_jet(other["rows"][0], size, 2)[1][2]
                for row in other["rows"][1:]:
                    r, t = jet.read_jet(row, size, 2)
                    # Reverse the factors coherently. The commutator changes
                    # both R_2 and T_3, keeping all lower coefficients fixed.
                    delta = [[(c[i] + (-1)*c[j])*v for j, v in enumerate(line)] for i, line in enumerate(r[1])]
                    self.assertTrue(any(v != 0 for line in delta for v in line))
                    row["r_matrix"][2] = plane.encoded([[v + w for v, w in zip(line, change)]
                                                         for line, change in zip(r[2], delta)])
                    row["translation"][3] = plane.encoded([v + sum(line) for v, line in zip(t[3], delta)])
                raw = quadratic.serialized(other)
                generic_check(target, raw)
                with self.assertRaisesRegex(ValueError, "quadratic reconstruction"):
                    quadratic.check_native(target, raw)

    def test_cubic_translation_is_not_a_row_sum(self):
        other = deepcopy(self.sources["X0"])
        row = other["rows"][1]
        row["translation"][3] = plane.encoded([sum(line) for line in codec.matrix(row["r_matrix"][2], 3)])
        with self.assertRaisesRegex(ValueError, "Flat-unit coefficient"):
            generic_check("X0", quadratic.serialized(other))

    def test_swapped_exceptional_curves(self):
        other = deepcopy(self.sources["X2"])
        a, b = other["rows"][-2:]
        for key in a.keys() - {"class"}:
            a[key], b[key] = b[key], a[key]
        raw = quadratic.serialized(other)
        generic_check("X2", raw)
        with self.assertRaisesRegex(ValueError, "quadratic reconstruction"):
            quadratic.check_native("X2", raw)

    def test_untrusted_regeneration(self):
        other = deepcopy(self.sources["X0"])
        other["provenance"]["geometric_comparison"] = "proved"
        with self.assertRaisesRegex(ValueError, "pinned primitive evidence"):
            quadratic.check_native("X0", quadratic.serialized(other), expected=other)

    def test_unpinned_native_archives(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name in plane.EVIDENCE.values():
                (folder / name).write_bytes((quadratic.DIRECTORY / name).read_bytes())
            path = folder / plane.EVIDENCE["elliptic"]
            path.write_bytes(path.read_bytes() + b" ")
            for target in PINS:
                with self.subTest(target=target), self.assertRaisesRegex(ValueError, "archive digest"):
                    quadratic.calibration(target, folder)


if __name__ == "__main__":
    unittest.main()

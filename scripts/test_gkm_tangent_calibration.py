"""Native tangent-to-Novikov calibration conversion and corruption regressions."""
import copy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gkm_novikov_action as nov
import gkm_plane_primitive_calibration as plane
import gkm_semisimple_action as jet
import gkm_tangent_calibration as bridge


def raw(value):
    return json.dumps(value, sort_keys=True).encode()


class TangentCalibration(unittest.TestCase):
    def test_energy_zero_preserves_the_ordered_native_jet(self):
        for target, order in (("X0", 0), ("X1", 1), ("X2", 2)):
            with self.subTest(target=target, order=order):
                origin = jet.packet(target, order)
                native = raw(origin)
                held = bridge.calibration(native, target, order)
                request, row = held["request"], held["rows"][0]
                self.assertEqual(request["classes"], [[0] * len(request["curve_generators"])])
                self.assertEqual(row["r_matrix"], origin["r_matrix"])
                self.assertEqual(row["translation"], origin["translation"])
                self.assertEqual(held["provenance"]["native_jet_sha256"], jet.sha(native))
                self.assertEqual(held, bridge.check(raw(held), native, target, order))
                packet = nov.packet(target, order, 0, raw(held))
                self.assertEqual(nov.check(raw(packet), target, order, 0, raw(held)), packet)
                source, native_ns, prefix = bridge.combined_source(origin, packet, raw(held))
                self.assertNotIn("UnmarkedGenusTwoComparison", source)
                self.assertNotIn("tangent_genusTwoHodge", source)
                audits = dict(bridge.combined_audits(order, native_ns, prefix))
                self.assertNotIn("tangent_genusTwoHodge", audits[prefix])

    def test_native_tangent_cubic_sewing(self):
        for target in ("X0", "X1", "X2"):
            with self.subTest(target=target):
                origin = jet.packet(target, 3)
                held = raw(bridge.calibration(raw(origin), target, 3))
                packet = nov.packet(target, 3, 0, held)
                source, native_ns, prefix = bridge.combined_source(origin, packet, held)
                self.assertIn("import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoPacket", source)
                self.assertIn("import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoComparison", source)
                self.assertIn("GiventalNovikovJet.Certified.of_classical D", source)
                self.assertIn("SurfaceClassicalFrame.certified X", source)
                comparison = source.split("theorem tangent_genusTwoHodge", 1)[1]
                self.assertIn("frameCertified.flatTensor certified 0", comparison)
                self.assertIn(f"{native_ns}.inSurfaceBasis B.geometry.chern", comparison)
                self.assertIn("tangent_surfaceGraphClass", comparison)
                self.assertIn("UnmarkedGenusTwo.comparison X", comparison)
                self.assertIn(f"{native_ns}.class_theory_eq", comparison)
                for name in ("tangent_matrix", "tangent_translation", "cubicInputs",
                             "surfaceGenusTwo", "surfaceGenusTwoSewing", "tangent_genusTwoHodge"):
                    self.assertEqual(source.count(f"#print axioms {prefix}.{name}\n"), 1)
                for extra in ((), ("tangent_surface_at_order",)):
                    audits = dict(bridge.combined_audits(3, native_ns, prefix, *extra))
                    self.assertIn("tangent_genusTwoHodge", audits[prefix])
                    self.assertIn("class_theory_eq", audits[native_ns])
                    self.assertTrue(set(extra) <= set(audits[prefix]))

    def test_higher_tangent_order_uses_complete_cubic_comparison(self):
        origin = jet.packet("X0", 4)
        held = raw(bridge.calibration(raw(origin), "X0", 4))
        packet = nov.packet("X0", 4, 0, held)
        source, native_ns, prefix = bridge.combined_source(origin, packet, held)
        self.assertIn(f"{native_ns}.classExpression_independent ({native_ns}.canonicalJet 3)", source)
        self.assertEqual(source.count(f"#print axioms {prefix}.tangent_genusTwoHodge\n"), 1)
        self.assertIn("tangent_genusTwoHodge", bridge.bindings(4))

    def test_equivalent_frame_fraction_uses_direct_proof(self):
        origin = jet.packet("X0", 3)
        held = raw(bridge.calibration(raw(origin), "X0", 3))
        packet = nov.packet("X0", 3, 0, held)
        row = packet["rows"][0]["projector_to_surface"][0]
        row[0] = with_common_character(row[0])
        nov.check(raw(packet), "X0", 3, 0, held)
        source, _, _ = bridge.combined_source(origin, packet, held)
        self.assertNotIn("SurfaceClassicalFrame.certified X", source)
        self.assertIn("inverseForward := by", source)
        self.assertIn("theorem surfaceGenusTwoSewing", source)
        self.assertIn("theorem tangent_genusTwoHodge", source)

    def test_reject_an_altered_native_loop_even_with_correct_euler(self):
        origin = jet.packet("X1", 1)
        zero = jet.encode(jet.RF.constant(0))
        # The identity loop and zero translation satisfy the generic symplectic and unit laws.
        for i, row in enumerate(origin["r_matrix"][1]):
            row[i] = zero
            origin["translation"][2][i] = zero
        with self.assertRaisesRegex(ValueError, "independently requested calibration"):
            bridge.calibration(raw(origin), "X1", 1)

    def test_check_binds_native_source_and_full_v2_calibration(self):
        native = raw(jet.packet("X2", 1))
        expected = bridge.calibration(native, "X2", 1)
        for field in ("class", "metric", "inverse_metric", "surface_to_projector",
                      "projector_to_surface", "r_matrix", "translation"):
            wrong = copy.deepcopy(expected)
            wrong["rows"][0][field] = []
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "differs"):
                bridge.check(raw(wrong), native, "X2", 1)
        with self.assertRaisesRegex(ValueError, "differs"):
            bridge.check(raw(expected), native + b"\n", "X2", 1)
        with self.assertRaises(ValueError):
            bridge.check(raw(expected), native, "X1", 1)


def with_common_character(value):
    """Leave x as an explicit common factor in numerator and denominator."""
    x = {(1, 0): Fraction(1)}
    return jet.encode(jet.RF.from_json(value) * jet.RF(x, x))


class PositiveEnergyTangentCalibration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.native = raw(jet.packet("X0", plane.ORDER))
        cls.calibration = plane.calibration()

    def test_native_zero_row_uses_exact_field_equality(self):
        quantum = copy.deepcopy(self.calibration)
        entry = quantum["rows"][0]["r_matrix"][1][0][0]
        value = jet.RF.from_json(entry)
        alternate = with_common_character(entry)
        self.assertNotEqual(alternate, entry)
        self.assertNotEqual(value, 0)
        self.assertEqual(jet.RF.from_json(alternate), value)
        quantum["rows"][0]["r_matrix"][1][0][0] = alternate
        self.assertEqual(bridge.check(raw(quantum), self.native, "X0", plane.ORDER, plane.ENERGY), quantum)

    def test_incorrect_zero_loop_and_swapped_basis_are_rejected(self):
        zero_loop = copy.deepcopy(self.calibration)
        zero_loop["rows"][0]["r_matrix"][1][0][0] = jet.encode(jet.RF.constant(0))
        swapped = copy.deepcopy(self.calibration)
        matrix = swapped["rows"][0]["surface_to_projector"]
        for row in matrix:
            row[0], row[1] = row[1], row[0]
        for field, invalid in (("r_matrix", zero_loop), ("surface_to_projector", swapped)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Zero curve row differs"):
                bridge.check(raw(invalid), self.native, "X0", plane.ORDER, plane.ENERGY)

    def test_replay_binds_positive_plane_line_and_noncanonical_native_fraction(self):
        quantum = copy.deepcopy(self.calibration)
        row = quantum["rows"][0]
        row["translation"][2][0] = with_common_character(row["translation"][2][0])
        self.assertNotEqual(row["translation"][2][0], self.calibration["rows"][0]["translation"][2][0])
        held = raw(quantum)
        packet = nov.packet("X0", plane.ORDER, plane.ENERGY, held)
        self.assertEqual([r["class"] for r in packet["rows"]], [[0], [1]])
        self.assertNotEqual(jet.RF.from_json(packet["rows"][1]["r_matrix"][1][0][1]), 0)

        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            native_path, calibration_path = directory / "native.json", directory / "plane.json"
            packet_path, output_path = directory / "packet.json", directory / "Tangent.lean"
            native_path.write_bytes(self.native)
            calibration_path.write_bytes(held)
            command = [sys.executable, "-B", bridge.__file__, "replay", str(packet_path),
                       "--calibration", str(calibration_path), "--native-jet", str(native_path),
                       "--target", "X0", "--order", str(plane.ORDER), "--energy", str(plane.ENERGY),
                       "--output", str(output_path)]

            # Alter only the positive R1 diagonal and its flat-unit translation.
            # This is a different valid first-order jet over the same moving frame.
            alternative = copy.deepcopy(quantum)
            positive = alternative["rows"][1]
            matrix, translation = positive["r_matrix"][1], positive["translation"][2]
            matrix[0][0] = jet.encode(jet.RF.from_json(matrix[0][0]) + 1)
            translation[0] = jet.encode(jet.RF.from_json(translation[0]) + 1)
            altered = nov.packet("X0", plane.ORDER, plane.ENERGY, raw(alternative))
            nov.check(raw(altered), "X0", plane.ORDER, plane.ENERGY, raw(alternative))
            wrong = copy.deepcopy(packet)
            wrong["rows"][1] = altered["rows"][1]
            packet_path.write_bytes(raw(wrong))
            rejected = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("independently held calibration", rejected.stderr)
            self.assertFalse(output_path.exists())

            packet_path.write_bytes(raw(packet))
            replay = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            report = json.loads(replay.stdout)
            self.assertEqual(report["energy"], plane.ENERGY)
            self.assertEqual(report["packet_sha256"], jet.sha(packet_path.read_bytes()))
            self.assertEqual(report["calibration_sha256"], jet.sha(held))
            owner = report["certified"].rsplit(".", 1)[0]
            self.assertEqual(report["tangent_surfaceGraphClass"], owner + ".tangent_surfaceGraphClass")
            self.assertNotIn("tangent_genusTwoHodge", report)
            self.assertIn("#print axioms " + owner + ".source_binding", output_path.read_text())


if __name__ == "__main__":
    unittest.main()

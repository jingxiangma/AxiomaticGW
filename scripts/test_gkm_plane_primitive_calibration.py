"""Exercise the extra native binding beyond the bounded Novikov identities."""
import copy
import unittest

import gkm_plane_primitive_calibration as native


class PlanePrimitiveCalibrationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = native.calibration()

    def test_positive_frame(self):
        report = native.check_native(native.serialized(self.source), self.source)
        self.assertEqual(report["request"]["classes"], [[0], [1]])
        positive = report["rows"][1]
        for key in ("r_matrix", "surface_to_projector"):
            entries = positive[key][1] if key == "r_matrix" else positive[key]
            self.assertNotEqual(native.jet.RF.from_json(entries[0][1]), 0)

    def test_native_rule_rejects_different_symplectic_loop(self):
        other = copy.deepcopy(self.source)
        row = other["rows"][1]
        for values in (*row["r_matrix"][1], row["translation"][2]):
            for i, value in enumerate(values):
                values[i] = native.jet.encode(2 * native.jet.RF.from_json(value))
        raw = native.serialized(other)
        exchange = native.exchange
        packet = native.serialized(exchange.packet("X0", 1, 3, raw))
        exchange.check(packet, "X0", 1, 3, raw)
        with self.assertRaisesRegex(ValueError, "differs from native evidence"):
            native.check_native(raw, self.source)


if __name__ == "__main__":
    unittest.main()

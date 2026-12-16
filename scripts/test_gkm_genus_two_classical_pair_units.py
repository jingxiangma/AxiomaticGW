"""Guard the native request frame and denominator-one polynomial replay."""
import json
import unittest
from pathlib import Path

from gkm_genus_two_classical_pair_units import emit


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-classical-pair-units.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairUnitReplay.lean"


class ClassicalPairUnitTests(unittest.TestCase):
    def test_archive_regenerates_complete_replay(self):
        raw = REPORT.read_bytes()
        self.assertEqual(emit(raw), REPLAY.read_text())
        packet = json.loads(raw)
        packet["cases"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            emit(json.dumps(packet).encode())

    def test_denominator_change_preserving_ordinary_value(self):
        packet = json.loads(REPORT.read_bytes())
        row = next(r for r in packet["cases"] if r["target"] == "X2" and r["powers"] == [2, 3])
        self.assertEqual(row["ordinary"], [0, 1])
        # 1+x evaluates to one at the origin, but changes the full rational function.
        row["equivariant"]["denominator"].append([[1, 0], [1, 1]])
        with self.assertRaisesRegex(ValueError, "denominator one"):
            emit(json.dumps(packet).encode())

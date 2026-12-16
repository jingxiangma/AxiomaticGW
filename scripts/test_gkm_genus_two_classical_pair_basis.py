"""Test full-fraction comparison for marked basis pairs whose ordinary value vanishes."""
import json
import unittest
from pathlib import Path

from gkm_genus_two_classical_pair_basis import check


REPORT = Path(__file__).resolve().parents[1] / "environments/gkm-genus-two-classical-pair-basis.json"


class ClassicalPairBasisTests(unittest.TestCase):
    def test_native_archive(self):
        check(REPORT.read_bytes())

    def test_deleted_character_term_with_zero_specialization(self):
        packet = json.loads(REPORT.read_bytes())
        row = next(r for r in packet["cases"] if r["target"] == "X2"
                   and r["powers"] == [1, 1] and r["labels"] == ["H", "E1"])
        self.assertEqual(row["ordinary"], [0, 1])
        self.assertTrue(row["equivariant"]["numerator"].pop())
        with self.assertRaisesRegex(ValueError, "Incorrect two-marked constant-map function"):
            check(json.dumps(packet).encode())

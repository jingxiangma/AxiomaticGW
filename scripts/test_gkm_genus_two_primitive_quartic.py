"""Check exact fourth descendants against the full primitive GKM request frame."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from gkm_genus_two_primitive_quartic import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-primitive-quartic.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveQuarticReplay.lean"


class GenusTwoPrimitiveQuarticTests(unittest.TestCase):
    def test_complete_regeneration(self):
        raw = REPORT.read_bytes()
        self.assertEqual(emit(raw), REPLAY.read_text())
        self.assertEqual([len(rows) for rows in REQUESTS.values()], [3, 8, 15])
        nonzero = [(c["target"], c["class"], c["labels"], c["ordinary"])
                   for c in json.loads(raw)["cases"] if c["ordinary"] != [0, 1]]
        self.assertCountEqual(nonzero, [("X0", [1], ["H"], [-1, 960]),
                                        ("X1", [0, 1], ["unit"], [-1, 120])])

    def test_wrong_genus_class_and_power(self):
        for field, wrong in (("genus", 1), ("class", [2]), ("powers", [5])):
            with self.subTest(field=field):
                report = json.loads(REPORT.read_bytes())
                report["cases"][0][field] = wrong
                with self.assertRaises(ValueError):
                    emit(json.dumps(report).encode())

    def test_changed_full_function_at_zero_ordinary_value(self):
        report = json.loads(REPORT.read_bytes())
        row = next(c for c in report["cases"] if c["target"] == "X2"
                   and c["class"] == [1, 0, 0] and c["labels"] == ["E1"])
        self.assertEqual(row["ordinary"], [0, 1])
        self.assertTrue(row["equivariant"]["numerator"])
        row["equivariant"]["numerator"] = []
        source = emit(json.dumps(report).encode(), directions={("X2", 0)})
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Forged.lean"
            path.write_text(source)
            run = subprocess.run(["lake", "env", "lean", "--threads=1", str(path)], cwd=ROOT,
                                 capture_output=True, text=True, timeout=300)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("unsolved goals", run.stdout + run.stderr)
        self.assertNotIn("maximum number of heartbeats", run.stdout + run.stderr)

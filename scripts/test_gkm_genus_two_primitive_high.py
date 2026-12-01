"""Check native primitive genus-two coverage and sensitivity to exact fixed-point formulas."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from gkm_genus_two_primitive_high import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-primitive-high.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveHighReplay.lean"


class GenusTwoPrimitiveHighTests(unittest.TestCase):
    def test_canonical_frame(self):
        raw = REPORT.read_bytes()
        source = emit(raw)
        self.assertEqual(source, REPLAY.read_text())
        self.assertEqual([len(rows) for rows in REQUESTS.values()], [6, 16, 30])
        data = json.loads(raw)
        data["cases"].reverse()
        def remove_digest(text):
            return [line for line in text.splitlines() if not line.startswith("Report SHA256:")]

        self.assertEqual(remove_digest(source), remove_digest(emit(json.dumps(data).encode())))

    def test_missing_row_and_changed_power(self):
        for change in ("missing", "power"):
            data = json.loads(REPORT.read_bytes())
            if change == "missing":
                data["cases"].pop()
            else:
                data["cases"][-1]["powers"] = [7]
            with self.subTest(change=change), self.assertRaises(ValueError):
                emit(json.dumps(data).encode())

    def test_swapped_exceptional_functions_fail_in_lean(self):
        raw = json.loads(REPORT.read_bytes())
        rows = {c["labels"][0]: c for c in raw["cases"] if c["target"] == "X2"
                and c["class"] == [1, 0, 0] and c["powers"] == [5]}
        left, right = rows["E1"], rows["E2"]
        self.assertEqual(left["ordinary"], right["ordinary"])
        self.assertNotEqual(left["equivariant"], right["equivariant"])
        left["equivariant"], right["equivariant"] = right["equivariant"], left["equivariant"]
        source = emit(json.dumps(raw).encode(), directions={("X2", 0)})
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "Forged.lean"
            file.write_text(source)
            run = subprocess.run(["lake", "env", "lean", "--threads=1", str(file)], cwd=ROOT,
                                 text=True, capture_output=True, timeout=300)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("unsolved goals", run.stdout + run.stderr)
        self.assertNotIn("maximum number of heartbeats", run.stdout + run.stderr)

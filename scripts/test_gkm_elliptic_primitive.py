"""Verify the exact primitive genus-one archive and its rejection of forged functions."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from gkm_elliptic_primitive import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-elliptic-primitive.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/PrimitiveEllipticReplay.lean"


class PrimitiveEllipticTests(unittest.TestCase):
    def test_exact_coverage(self):
        raw = REPORT.read_bytes()
        self.assertEqual(emit(raw), REPLAY.read_text())
        self.assertEqual([len(rows) for rows in REQUESTS.values()], [12, 32, 60])
        altered = json.loads(raw)
        altered["cases"].pop()
        with self.assertRaisesRegex(ValueError, "coverage"):
            emit(json.dumps(altered).encode())

    def test_rejects_equivariant_primary_with_same_specialization(self):
        changed = json.loads(REPORT.read_bytes())
        primary = next(c for c in changed["cases"] if c["target"] == "X0" and c["labels"] == ["pt"]
                       and c["powers"] == [0])
        self.assertEqual(primary["ordinary"], [0, 1])
        primary["equivariant"]["numerator"] = [[[1, 0], [1, 1]]]
        with tempfile.TemporaryDirectory() as folder:
            proof = Path(folder) / "Changed.lean"
            proof.write_text(emit(json.dumps(changed).encode(), targets={"X0"}))
            run = subprocess.run(["lake", "env", "lean", "--threads=1", str(proof)], cwd=ROOT,
                                 text=True, capture_output=True, timeout=300)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("unsolved goals", run.stdout + run.stderr)
            self.assertNotIn("maximum number of heartbeats", run.stdout + run.stderr)

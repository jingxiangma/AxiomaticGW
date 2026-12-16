"""Check the five positive recurrence seeds against the retained wall equations."""
import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

from gkm_genus_two_primitive_high_seeds import REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-primitive-high-seeds.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveHighSeeds.lean"


class PrimitiveHighSeedTests(unittest.TestCase):
    def test_native_frame_regenerates(self):
        self.assertEqual(emit(REPORT.read_bytes()), REPLAY.read_text())
        self.assertEqual([len(rows) for rows in REQUESTS.values()], [15, 40, 75])
        missing = json.loads(REPORT.read_bytes())
        missing["cases"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            emit(json.dumps(missing).encode())

    def test_vanishing_constant_does_not_hide_a_changed_character(self):
        original = REPORT.read_bytes()
        packet = json.loads(original)
        row = next(r for r in packet["cases"] if
                   (r["target"], r["class"], r["powers"], r["labels"]) ==
                   ("X2", [1, 0, 0], [7], ["E1"]))
        self.assertEqual(row["ordinary"], [0, 1])
        self.assertTrue(row["equivariant"]["numerator"])
        row["equivariant"]["numerator"] = []
        def check(raw, path):
            source = emit(raw, directions={("X2", 0)})
            path.write_text(source)
            line = next(i for i, text in enumerate(source.splitlines(), 1)
                        if "embed (numerators 0 2) := by wall_row" in text)
            run = subprocess.run(["lake", "env", "lean", "--threads=1", str(path)], cwd=ROOT,
                                 capture_output=True, text=True, timeout=300)
            return run.returncode, run.stdout + run.stderr, line

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            status, output, _ = check(original, root / "Original.lean")
            self.assertEqual(status, 0, output)
            status, output, line = check(json.dumps(packet).encode(), root / "Forged.lean")
        self.assertNotEqual(status, 0)
        errors = re.findall(r"Forged\.lean:(\d+):\d+: error(?:\([^)]*\))?:", output)
        self.assertEqual(errors, [str(line)], output)
        self.assertNotIn("maximum number of heartbeats", output)

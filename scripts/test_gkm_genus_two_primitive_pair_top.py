"""Check the full two-marked frame and a forged equivariant numerator at ordinary zero."""
import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

from gkm_genus_two_primitive_pair_top import PAIRS, REQUESTS, emit

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-primitive-pair-top.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoPrimitivePairNativeReplay.lean"


class PrimitivePairTopTests(unittest.TestCase):
    def test_native_frame_regenerates(self):
        raw = REPORT.read_bytes()
        self.assertEqual(REPLAY.read_text(), emit(raw))
        rows = json.loads(raw)["cases"]
        self.assertEqual(len(rows), 36)
        for target, generators in PAIRS.items():
            for d, pair in enumerate(generators):
                degree = [int(j == d) for j in range(len(generators))]
                frame = {tuple(row["powers"]): row for row in rows
                         if row["target"] == target and row["class"] == degree}
                for r in range(3):
                    direct, swapped = frame[(r, 5-r)], frame[(5-r, r)]
                    self.assertEqual(direct["labels"], list(pair))
                    self.assertEqual(swapped["labels"], list(reversed(pair)))
                    self.assertEqual(direct["equivariant"], swapped["equivariant"])
                    self.assertEqual(direct["ordinary"], swapped["ordinary"])
        self.assertEqual(sum(len(cases) for cases in REQUESTS.values()), 36)
        incomplete = json.loads(raw)
        incomplete["cases"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            emit(json.dumps(incomplete).encode())

    def test_changed_character_at_ordinary_zero(self):
        original = REPORT.read_bytes()
        packet = json.loads(original)
        row = next(row for row in packet["cases"] if
                   (row["target"], row["class"], row["powers"], row["labels"]) ==
                   ("X2", [0, 0, 1], [2, 3], ["E1", "E2"]))
        self.assertEqual(row["ordinary"], [0, 1])
        self.assertEqual(len(row["equivariant"]["numerator"]), 2)
        row["equivariant"]["numerator"].pop()

        def check(raw, path):
            source = emit(raw, directions={("X2", 2)}, rows=[2])
            path.write_text(source)
            line = next(i for i, text in enumerate(source.splitlines(), 1)
                        if "equivariant 2 := by pair_row" in text)
            result = subprocess.run(["lake", "env", "lean", "--threads=1", str(path)],
                                    cwd=ROOT, capture_output=True, text=True, timeout=300)
            return result.returncode, result.stdout + result.stderr, line

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            status, output, _ = check(original, root / "Original.lean")
            self.assertEqual(status, 0, output)
            status, output, line = check(json.dumps(packet).encode(), root / "Forged.lean")
        self.assertNotEqual(status, 0)
        errors = re.findall(r"Forged\.lean:(\d+):\d+: error(?:\([^)]*\))?:", output)
        self.assertEqual(errors, [str(line)], output)
        self.assertNotIn("maximum number of heartbeats", output)

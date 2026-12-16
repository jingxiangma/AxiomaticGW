"""Check the native exceptional-divisor frame, including the nonzero first-axis lift."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

from gkm_bl2_higher_exceptional_divisor_pairs import DIRECT, NAMESPACE, REQUESTS, SHIFTED, emit
from gkm_research_query import equivariant_fixture, incoming_claim

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-bl2-higher-exceptional-divisor-pairs.json"
REPLAY = ROOT / "AxiomaticGW/GKM/Fixtures/BlowupTwoHigherExceptionalDivisorReplay.lean"


class HigherExceptionalDivisorPairs(unittest.TestCase):
    def test_each_ordered_query_selects_the_registered_native_row(self):
        raw = REPORT.read_bytes()
        cases = json.loads(raw)["cases"]
        self.assertEqual(len(cases), 26)
        for index, (beta, powers, labels) in enumerate(REQUESTS["X2"]):
            query = {"target": "X2", "genus": 2, "class": list(beta),
                     "insertions": [[label, power] for label, power in zip(labels, powers)]}
            with self.subTest(index=index):
                claim = incoming_claim(query, raw)
                self.assertEqual((list(beta), list(powers), list(labels)),
                                 tuple(cases[index][key] for key in ("class", "powers", "labels")))
                self.assertEqual(claim["equivariant"], cases[index]["equivariant"])
                self.assertEqual(equivariant_fixture(claim),
                                 (f"GKM.Fixtures.{NAMESPACE}", f"GKM.{NAMESPACE}", index))

    def test_public_command_rejects_a_character_with_the_same_ordinary_value(self):
        query = {"target": "X2", "genus": 2, "class": [3, 0, 0],
                 "insertions": [["H", 0], ["H", 4]]}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            request = root / "query.json"
            request.write_text(json.dumps(query))
            command = [sys.executable, "-B", str(ROOT / "scripts/gw_query.py"), str(request)]

            def run(report, name):
                cert = root / f"{name}.lean"
                result = subprocess.run([*command, "--gkm-report", str(report), "--certificate", str(cert),
                                         "--timeout", "180"], cwd=ROOT, capture_output=True, text=True,
                                        timeout=420)
                return result, cert

            result, cert = run(REPORT, "Original")
            self.assertEqual(result.returncode, 0, result.stderr)
            accepted = json.loads(result.stdout)
            self.assertEqual(accepted["ordinary_rational"], [0, 1])
            self.assertEqual(accepted["gkm_comparison"]["higher_exceptional_divisor_pair_row"], 6)
            self.assertIn(accepted["equivariant_comparison_theorem"], accepted["axioms"])
            self.assertIn(f"gkmFunction = GKM.{NAMESPACE}.equivariant 6", cert.read_text())

            altered = json.loads(REPORT.read_bytes())
            altered["cases"][6]["equivariant"]["numerator"] = [[[1, 0], [1, 1]]]
            forged = root / "altered.json"
            forged.write_text(json.dumps(altered))
            claim = incoming_claim(query, forged.read_bytes())
            self.assertEqual(claim["ordinary"], [0, 1])
            self.assertEqual(claim["higher_exceptional_divisor_pair_row"], 6)
            result, cert = run(forged, "Forged")
            self.assertNotEqual(result.returncode, 0)
            failure = json.loads(result.stderr)
            self.assertEqual(failure["status"], "unverified")
            self.assertIn("Lean did not certify the query", failure["error"])
            self.assertFalse(cert.exists())

    def test_complete_replay_and_unit_controls(self):
        raw = REPORT.read_bytes()
        self.assertEqual(emit(raw), REPLAY.read_text())
        self.assertEqual((len(REQUESTS["X2"]), len(DIRECT["X2"]), len(SHIFTED)), (26, 22, 4))
        source = json.loads(raw)
        source["vertex_reduction"]["unit_controls"][0]["equivariant"]["numerator"] = [[[1, 0], [1, 1]]]
        with self.assertRaisesRegex(ValueError, "Changed unit replacement integral"):
            emit(json.dumps(source).encode())
        source = json.loads(raw)
        source["vertex_reduction"]["direct_controls"].pop()
        with self.assertRaisesRegex(ValueError, "Changed direct admcycles controls"):
            emit(json.dumps(source).encode())

    def test_missing_or_swapped_request(self):
        source = json.loads(REPORT.read_bytes())
        source["cases"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            emit(json.dumps(source).encode())
        source = json.loads(REPORT.read_bytes())
        source["cases"][0]["labels"] = ["H", "E2"]
        with self.assertRaisesRegex(ValueError, "Changed request"):
            emit(json.dumps(source).encode())

    def test_forged_degree_four_hodge_value_fails_lean(self):
        raw = REPORT.read_bytes()
        packet = json.loads(raw)
        ledgers = packet["vertex_reduction"]["vertices_by_degree"]
        lower = {(tuple(r["lambda"]), tuple(r["psi"])) for r in ledgers["3"]}
        row = next(r for r in ledgers["4"] if (tuple(r["lambda"]), tuple(r["psi"])) not in lower)
        num, den = row["value"]
        row["value"] = [num + den, den]
        with tempfile.TemporaryDirectory() as directory:
            for data, name in ((raw, "Original"), (json.dumps(packet).encode(), "Forged")):
                path = Path(directory) / f"{name}.lean"
                source = emit(data)
                path.write_text(source)
                run = subprocess.run(["lake", "env", "lean", "--threads=1", str(path)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=300)
                output = run.stdout + run.stderr
                if name == "Original":
                    self.assertEqual(run.returncode, 0, output)
                else:
                    self.assertNotEqual(run.returncode, 0)
                    line = next(i for i, s in enumerate(source.splitlines(), 1)
                                if s.startswith("theorem vertices_checked")) + 1
                    errors = re.findall(r"Forged\.lean:(\d+):\d+: error(?:\([^)]*\))?:", output)
                    self.assertEqual(errors, [str(line)], output)
                    self.assertNotIn("maximum number of heartbeats", output)

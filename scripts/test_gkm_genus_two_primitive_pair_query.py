"""Exercise archived, submitted and single-query primitive genus-two pair routing."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from gkm_genus_two_primitive_pair_top import REQUESTS
from gkm_research_query import KIND, equivariant_fixture, incoming_claim

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-primitive-pair-top.json"


class PrimitivePairQuery(unittest.TestCase):
    def test_every_marked_order_and_existing_fiber_route(self):
        raw = REPORT.read_bytes()
        for target, cases in REQUESTS.items():
            for beta, powers, labels in cases:
                query = {"target": target, "genus": 2, "class": list(beta),
                         "insertions": [[label, p] for label, p in zip(labels, powers)]}
                with self.subTest(query=query):
                    claim = incoming_claim(query, raw)
                    row = claim["genus_two_primitive_pair_top_row"]
                    self.assertEqual((row["target"], row["direction"], row["power"]),
                                     (target, beta.index(1), powers[0]))
                    self.assertEqual(equivariant_fixture(claim)[2], powers[0])
        fiber = {"target": "X1", "genus": 2, "class": [0, 1],
                 "insertions": [["unit", 2], ["unit", 3]]}
        legacy = ROOT / "environments/gkm-f1-fiber-pairs.json"
        claim = incoming_claim(fiber, legacy.read_bytes())
        self.assertIn("f1_energy_two_row", claim)
        self.assertNotIn("genus_two_primitive_pair_top_row", claim)

    def test_public_offline_and_submitted_fraction(self):
        def invoke(query, stem, folder, report=None):
            request = folder / "query.json"
            request.write_text(json.dumps(query))
            certificate = folder / (stem + ".lean")
            command = [sys.executable, "-B", str(ROOT / "scripts/gw_query.py"), str(request),
                       "--certificate", str(certificate), "--timeout", "240"]
            if report is not None:
                command.extend(["--gkm-report", str(report)])
            return (subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=540),
                    certificate)

        def checked(run, certificate, expected):
            self.assertEqual(run.returncode, 0, run.stderr)
            result = json.loads(run.stdout)
            self.assertEqual(result["ordinary_rational"], expected)
            for key in ("packet_binding_theorem", "equivariant_comparison_theorem",
                        "ordinary_specialization_theorem", "equivariant_descendant_theorem"):
                self.assertIn(result[key], result["axioms"], key)
            self.assertIn("GKM.GenusTwoPrimitivePair.geometric", certificate.read_text())
            return result

        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            plane = {"target": "X0", "genus": 2, "class": [1], "insertions": [["H", 3], ["unit", 2]]}
            run, cert = invoke(plane, "Offline", folder)
            offline = checked(run, cert, [7, 480])
            self.assertEqual(offline["gkm_reference"]["path"], str(REPORT.relative_to(ROOT)))

            strict = {"target": "X2", "genus": 2, "class": [0, 0, 1],
                      "insertions": [["E1", 2], ["E2", 3]]}
            run, cert = invoke(strict, "Archived", folder, REPORT)
            accepted = checked(run, cert, [0, 1])
            self.assertEqual(accepted["gkm_comparison"]["equivariant"], accepted["equivariant_fraction"])

            packet = json.loads(REPORT.read_bytes())
            row = next(row for row in packet["cases"] if
                       (row["target"], row["class"], row["powers"]) == ("X2", [0, 0, 1], [2, 3]))
            self.assertEqual(row["ordinary"], [0, 1])
            row["equivariant"]["numerator"].pop()
            packet["kind"], packet["cases"] = KIND, [row]
            forged = folder / "changed.json"
            forged.write_text(json.dumps(packet))
            self.assertEqual(incoming_claim(strict, forged.read_bytes())["ordinary"], [0, 1])
            run, cert = invoke(strict, "Forged", folder, forged)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("Lean did not certify the query", json.loads(run.stderr)["error"])
            self.assertFalse(cert.exists())

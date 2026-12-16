"""Public reconstruction of two-marked constant maps and comparison of complete native fractions."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from gkm_genus_two_classical_pair_basis import REQUESTS
from gkm_research_query import KIND, classical_pair_row, incoming_claim

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-classical-pair-basis.json"


class ClassicalPairQuery(unittest.TestCase):
    def test_full_frame_and_unit_archive(self):
        for t, rows in REQUESTS.items():
            for beta, powers, labels in rows:
                query = {"target": t, "class": list(beta), "genus": 2,
                         "insertions": [list(mark) for mark in zip(labels, powers)]}
                self.assertEqual(classical_pair_row(query)["powers"], list(powers))
        self.assertEqual(sum(map(len, REQUESTS.values())), 1050)
        q = {"target": "X1", "class": [0, 0], "genus": 2, "insertions": [["unit", 1], ["unit", 2]]}
        units = (ROOT / "environments/gkm-genus-two-classical-pair-units.json").read_bytes()
        self.assertEqual(incoming_claim(q, units)["genus_two_classical_pair_row"]["states"], [0, 0])

    def test_public_classical_pairs(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)

            def run(query, name, report=None):
                request = folder / "request.json"
                request.write_text(json.dumps(query))
                certificate = folder / (name + ".lean")
                command = [sys.executable, "-B", str(ROOT / "scripts/gw_query.py"), str(request),
                           "--certificate", str(certificate), "--timeout", "240"]
                if report is not None:
                    command.extend(["--gkm-report", str(report)])
                return (subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=530),
                        certificate)

            def accepted(q, name, ordinary, report=None):
                process, certificate = run(q, name, report)
                self.assertEqual(process.returncode, 0, process.stderr)
                result = json.loads(process.stdout)
                self.assertEqual(result["ordinary_rational"], ordinary)
                for field in ("packet_binding_theorem", "ordinary_comparison_theorem", "ordinary_geometric_comparison_theorem",
                              "equivariant_comparison_theorem", "ordinary_specialization_theorem",
                              "equivariant_descendant_theorem", "equivariant_descendant_specialization_theorem"):
                    self.assertIn(result[field], result["axioms"])
                return result, certificate.read_text()

            plane = {"target": "X0", "class": [0], "genus": 2, "insertions": [["unit", 1], ["H", 1]]}
            direct, proof = accepted(plane, "Plane", [-1, 320])
            self.assertIn("SurfaceGenusTwo.ClassicalPair.checkedEval_from_geometry", proof)
            self.assertEqual(direct["gkm_reference"]["path"], str(REPORT.relative_to(ROOT)))

            high = {"target": "X1", "class": [0, 0], "genus": 2,
                    "insertions": [["E1", 1000000], ["pt", 17]]}
            large, proof = accepted(high, "Large", [0, 1])
            self.assertEqual(large["equivariant_fraction"]["numerator"], [])
            self.assertNotIn("gkm_reference", large)
            self.assertIn("GenusTwoClassicalPairBasis.value_zero", proof)

            q = {"target": "X2", "class": [0, 0, 0], "genus": 2, "insertions": [["H", 2], ["E1", 2]]}
            packet = json.loads(REPORT.read_bytes())
            row = next(row for row in packet["cases"] if
                       (row["target"], row["labels"], row["powers"]) == ("X2", ["H", "E1"], [2, 2]))
            self.assertEqual(row["equivariant"]["numerator"], [[[2, 1], [-5, 288]]])
            packet["kind"], packet["cases"] = KIND, [row]
            incoming = folder / "native.json"
            # Multiply both polynomials by x, preserving the complete rational function.
            row["equivariant"] = {"numerator": [[[3, 1], [-5, 288]]], "denominator": [[[1, 0], [1, 1]]]}
            incoming.write_text(json.dumps(packet))
            compared, _ = accepted(q, "Submitted", [0, 1], incoming)
            self.assertIn(compared["submitted_presentation_theorem"], compared["axioms"])
            self.assertEqual(compared["equivariant_fraction"], row["equivariant"])
            row["equivariant"]["numerator"][0][1] = [-1, 288]
            incoming.write_text(json.dumps(packet))
            self.assertEqual(incoming_claim(q, incoming.read_bytes())["ordinary"], [0, 1])
            result, certificate = run(q, "Forged", incoming)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Lean did not certify the query", json.loads(result.stderr)["error"])
            self.assertFalse(certificate.exists())

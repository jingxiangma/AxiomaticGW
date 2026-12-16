"""Offline tests for the genus-two 2E support and constant-monomial certificate."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import gkm_hirzebruch_marked_binding as binding
import gkm_hirzebruch_marked_export as marked
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet


SHA256 = "27af1fd0bed2742fd5fbdb6a017b51101cecb7f871b9b29863be3f5fa302c634"


class MarkedBinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = marked.ARCHIVE.read_bytes()
        cls.request = exchange.request("X1", 3, 2)
        cls.source, [(cls.owner, cls.names)], cls.receipt = binding.prepare(
            cls.raw, request=cls.request, archive_sha256=SHA256)

    def test_receipt_and_audited_claims(self):
        self.assertEqual(self.owner, "AxiomaticGW.GKM.ImportedHirzebruchMarked_" + SHA256[:16])
        self.assertEqual(self.receipt["archive_sha256"], SHA256)
        self.assertEqual(self.receipt["lean_sha256"], jet.sha(self.source.encode()))
        self.assertNotIn("kernel_checked", self.receipt)
        self.assertEqual(self.receipt["geometric_applicability"], "required")
        self.assertEqual([self.receipt[k] for k in ("target", "class", "genus", "powers", "basis", "native_count")],
                         ["X1", [2, 0], 2, [0], ["unit", "H", "E1", "pt"], 30])
        self.assertIn(f'def archiveSHA256 : String := "{SHA256}"', self.source)
        self.assertEqual(set(self.names), {"request_binding", "incidence_binding", "archive_index",
                         "complete", "distinct_rows", "unique_support", "realized", "symmetry_orders",
                         "multiplicities", "marked_vertex", "marked_image", "insertions",
                         "edge_factors", "vertex_factors", "graph_constant"})
        for name in self.names:
            self.assertEqual(self.receipt[name], self.owner + "." + name)
            self.assertEqual(self.source.count("#print axioms " + self.receipt[name] + "\n"), 1)

    def test_archived_tensor_factors(self):
        self.assertIn("rows.Perm HirzebruchTwoMarkedSupport.enumerate", self.source)
        self.assertIn("rows[position r i]? = some (incidence r i)", self.source)
        self.assertIn("vertexOrder r i = (group.image Prod.fst).card", self.source)
        self.assertIn("parallelOrder r i = (group.filter fun p ↦ p.1 = 1).card", self.source)
        self.assertIn("deckOrder r i = ((incidence r i).2.map (·.2.2)).prod", self.source)
        self.assertIn("SurfaceFrames.OneBlowup.request.restrictions (markedImage r i) j", self.source)
        self.assertIn("amp r i = HirzebruchTwoWindow.graphConstant r (incidence r i)", self.source)
        self.assertIn("edge_factors, vertex_factors, List.map_map, multiplicities", self.source)
        self.assertNotIn("native_integral", self.source)

    def test_pins_and_request(self):
        with self.assertRaisesRegex(ValueError, "archive digest"):
            binding.prepare(self.raw + b" ", archive_sha256=SHA256)
        with self.assertRaisesRegex(ValueError, "calibration request"):
            binding.prepare(self.raw, request=exchange.request("X1", 2, 2))
        packet = jet.decode(self.raw)
        packet["class"] = [0, 1]  # Same energy, different Novikov coefficient.
        with self.assertRaisesRegex(ValueError, "schema"):
            binding.prepare(json.dumps(packet).encode())

    def test_rehashed_changed_automorphisms(self):
        packet = jet.decode(self.raw)
        cycle = next(row for r, i, row in marked.ordered_rows(packet) if r and i == 14)
        cycle["vertex_order"], cycle["parallel_order"] = 2, 1
        changed = json.dumps(packet).encode()
        with self.assertRaisesRegex(ValueError, "symmetry"):
            binding.prepare(changed, archive_sha256=jet.sha(changed))

    def test_unintegrated_constant_coefficient_is_required(self):
        packet = jet.decode(self.raw)
        center = next(row for r, i, row in marked.ordered_rows(packet) if not r and i == 5)
        terms = center["vertex_terms"][center["marked_vertex"]]
        term = binding._constant(list(reversed(terms)))
        self.assertEqual((term["hodge"], term["flags"]), ([0, 0], [0, 0]))
        # The integrated answer cannot detect this lower-codimension change.
        term["coefficient"]["numerator"][0][1][0] *= -1
        changed = json.dumps(packet).encode()
        with self.assertRaisesRegex(ValueError, "local class coefficient"):
            binding.prepare(changed, archive_sha256=jet.sha(changed))

    def test_failed_replay_does_not_publish(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                binding, "verify_stage", side_effect=ValueError("Missing axiom audit")):
            output = Path(tmp) / "MarkedLoci.lean"
            with self.assertRaisesRegex(ValueError, "Missing axiom audit"):
                binding.replay(self.raw, output, archive_sha256=SHA256)
            self.assertFalse(output.exists())

    def test_aliased_cli_output_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "marked.json"
            archive.write_bytes(self.raw)
            output = Path(tmp) / "MarkedLoci.lean"
            os.link(archive, output)
            result = subprocess.run([sys.executable, "-BS", "-W", "error", binding.__file__,
                                     str(archive), "--output", str(output)], text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("distinct archive and Lean paths", result.stderr)
            self.assertEqual(archive.read_bytes(), self.raw)

    @unittest.skipUnless(os.environ.get("GKM_CUBIC_LEAN") == "1", "Enable full Lean replays")
    def test_offline_lean_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "MarkedLoci.lean"
            receipt = binding.replay(self.raw, output, archive_sha256=SHA256)
            self.assertEqual(output.read_text(), self.source)
            self.assertEqual(receipt["kernel_checked"], [self.receipt[name] for name in self.names])
            self.assertEqual(receipt["lean_sha256"], jet.sha(output.read_bytes()))


if __name__ == "__main__":
    unittest.main()

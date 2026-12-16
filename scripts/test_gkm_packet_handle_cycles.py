"""Check the claim, graph truncation and ambient-test conventions for a native handle request."""
from pathlib import Path
import tempfile
import unittest

import gkm_novikov_action as nov
import gkm_packet_handle_cycles as cycles
from gkm_packet_descendant import select, verify_stage
from test_gkm_novikov_action import moving_plane, raw, source as scalar_jet


class HandleCyclesTest(unittest.TestCase):
    def setUp(self):
        self.frame = nov.request("X0", 1, 3)
        self.query = {"target": "X0", "genus": 2, "class": [1], "insertions": [["H", 2]]}

    def test_truncated_class_and_ordered_stability(self):
        selected = cycles.handle_request(self.query, self.frame)
        self.assertEqual(selected["dimension"], 4)
        with self.assertRaisesRegex(ValueError, "below the stable dimension"):
            select(self.query, self.frame)
        unmarked = cycles.handle_request({**self.query, "insertions": []}, self.frame)
        self.assertEqual(unmarked["powers"], [])
        for q in ({**self.query, "node_psi": [1, 0]}, {**self.query, "genus": 1, "insertions": []},
                  {**self.query, "genus": 0, "insertions": [["H", 0]] * 3}, {**self.query, "class": [2]}):
            with self.subTest(request=q), self.assertRaises(ValueError):
                cycles.handle_request(q, self.frame)

    def test_branch_selection_requires_a_powered_ordered_flag(self):
        query = {**self.query, "genus": 1, "node_psi": [0, 1], "expand_branch": "minus"}
        self.assertEqual(cycles.handle_request(query, self.frame)["indices"], [1])
        for changes in ({"expand_branch": "plus"}, {"expand_branch": "left"}, {"node_psi": [1]},
                        {"node_psi": [0, True]}, {"genus": 2}, {"auxiliary": 0}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                cycles.handle_request({**query, **changes}, self.frame)

    def test_native_tangent_preserves_the_zero_curve(self):
        selected = cycles.handle_request(self.query, self.frame)
        with self.assertRaisesRegex(ValueError, "only the zero curve"):
            cycles.claim_source("Packet", self.query, self.frame, selected, False, "NativeJet")

    def test_original_loop_uses_its_own_two_flags(self):
        query = {**self.query, "genus": 1, "class": [0], "node_psi": [1, 0],
                 "expand_branch": "plus", "original_loop_psi": "minus"}
        with self.assertRaisesRegex(ValueError, "needs order two"):
            cycles.handle_request(query, self.frame)
        with self.assertRaisesRegex(ValueError, "original loop flag"):
            cycles.handle_request({**query, "original_loop_psi": "old"}, self.frame)
        for m, expected in ((3, 0), (4, 4), (5, 10)):
            self.assertEqual(cycles.internal_loop_pairing([0] * m, m - 3, 0), expected)
            self.assertEqual(cycles.internal_loop_pairing([0] * m, 0, m - 3), expected)
            self.assertEqual(cycles.internal_loop_pairing([m - 3] + [0] * (m - 1), 0, 0), 0)

    def test_positive_order_two_branch_binding(self):
        frame = nov.request("X0", 2, 3)
        held = raw(scalar_jet("X0", 2, 3))
        packet = nov.packet("X0", 2, 3, held)
        source, prefix = nov.lean_source(packet, held)
        query = {"target": "X0", "genus": 1, "class": [1],
                 "insertions": [["unit", 0], ["H", 0], ["pt", 0], ["H", 0]],
                 "node_psi": [0, 1], "expand_branch": "minus", "original_loop_psi": "plus"}
        selected = cycles.handle_request(query, frame)
        claim, ns, audits = cycles.claim_source(prefix, query, frame, selected, False)
        self.assertIn("branch_reduction", audits)
        self.assertNotIn("cycle_reduction", audits)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verify_stage(folder, "Packet", source, [(prefix, nov.audited_theorems(2))], save_object=True)
            imports = cycles.claim_imports(audits) + "import Packet\n"
            verify_stage(folder, "Claim", imports + claim, [(ns, audits)])
            for original, changed in (("selectedBranch : Bool := false", "selectedBranch : Bool := true"),
                                      ("testPowers : Cut → ℕ := nodeInputs powers 0 1",
                                       "testPowers : Cut → ℕ := nodeInputs powers 1 0"),
                                      (".card = 7", ".card = 6"),
                                      ("labels testPowers = (4 : ℚ)", "labels testPowers = (5 : ℚ)"),
                                      ("originalFlag : Fin 2 := 0", "originalFlag : Fin 2 := 1")):
                self.assertIn(original, claim)
                with self.subTest(forgery=original), self.assertRaisesRegex(ValueError, "Lean rejected Altered"):
                    verify_stage(folder, "Altered", imports + claim.replace(original, changed), [(ns, audits)])

            old_only = {**query, "node_psi": [0, 0], "insertions": [["unit", 1], *query["insertions"][1:]]}
            del old_only["expand_branch"]
            selected = cycles.handle_request(old_only, frame)
            claim, ns, audits = cycles.claim_source(prefix, old_only, frame, selected, False)
            self.assertIn("original_loop_packet", audits)
            self.assertNotIn("branch_reduction", audits)
            verify_stage(folder, "OldOnly", cycles.claim_imports(audits) + "import Packet\n" + claim, [(ns, audits)])

    def test_curve_cotangent_and_insertion_binding(self):
        held = raw(moving_plane())
        packet = nov.packet("X0", 1, 3, held)
        source, prefix = nov.lean_source(packet, held)
        selected = cycles.handle_request(self.query, self.frame)
        claim, ns, audits = cycles.claim_source(prefix, self.query, self.frame, selected, False)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verify_stage(folder, "Packet", source, [(prefix, nov.audited_theorems(1))], save_object=True)
            imports = cycles.claim_imports(audits) + "import Packet\n"
            verify_stage(folder, "Claim", imports + claim, [(ns, audits)])
            for original, altered in (("⟨.hyperplane, 2⟩", "⟨.hyperplane, 1⟩"),
                                      ("def curve : X.Curve := b1", "def curve : X.Curve := b0"),
                                      ("Series := Pi.single (states s) 1", "Series := 0")):
                self.assertIn(original, claim)
                with self.subTest(forgery=original), self.assertRaisesRegex(ValueError, "Lean rejected Altered"):
                    verify_stage(folder, "Altered", imports + claim.replace(original, altered), [(ns, audits)])

    def test_elliptic_sewing_uses_the_imported_inverse_metric(self):
        query = {**self.query, "genus": 1, "insertions": [["H", 0], ["pt", 1]]}
        held = raw(moving_plane())
        packet = nov.packet("X0", 1, 3, held)
        source, prefix = nov.lean_source(packet, held)
        selected = cycles.handle_request(query, self.frame)
        claim, ns, audits = cycles.claim_source(prefix, query, self.frame, selected, False)
        self.assertTrue({"inverse_metric_sewing", "surface_metric_inverse", "surface_basis_sewing"} <= set(audits))
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verify_stage(folder, "Packet", source, [(prefix, nov.audited_theorems(1))], save_object=True)
            imports = cycles.claim_imports(audits) + "import Packet\n"
            verify_stage(folder, "Claim", imports + claim, [(ns, audits)])
            for original, forgery in (("(inverseNorm i) * x", "(inverseNorm i) * 0"),
                                      ("certified j k) • frameCertified", "certified j j) • frameCertified")):
                self.assertIn(original, claim)
                with self.subTest(alteration=forgery), self.assertRaisesRegex(ValueError, "Lean rejected Altered"):
                    verify_stage(folder, "Altered", imports + claim.replace(original, forgery), [(ns, audits)])


if __name__ == "__main__":
    unittest.main()

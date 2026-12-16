"""Claim binding and complementary precision for a labelled elliptic handle."""
from pathlib import Path
import tempfile
import unittest

import gkm_packet_elliptic_handle as handle
import gkm_novikov_action as nov
from gkm_packet_descendant import verify_stage
from test_gkm_novikov_action import moving_plane, raw


class EllipticHandleTest(unittest.TestCase):
    def setUp(self):
        self.frame = nov.request("X0", 1, 3)
        self.query = {"target": "X0", "class": [1], "insertions": [["unit", 0], ["H", 0], ["pt", 0]],
                      "node_psi": [1, 0]}

    def test_complementary_precision_and_ordered_nodes(self):
        selected = handle.select(self.query, self.frame)
        src, ns, _ = handle.query_source("Packet", self.query, self.frame, selected, False)
        flipped = {**self.query, "node_psi": [0, 1]}
        src2, ns2, _ = handle.query_source("Packet", flipped, self.frame, handle.select(flipped, self.frame), False)
        self.assertNotEqual(ns, ns2)
        self.assertIn("powers none = 1 ∧ powers (some none) = 0", src)
        self.assertIn("powers none = 0 ∧ powers (some none) = 1", src2)
        self.assertNotIn("native_tested_class", src)

    def test_rejects_wrong_degree_or_input_frame(self):
        for change in ({"node_psi": [0, 0]}, {"node_psi": [1, 1]}, {"class": [2]}, {"target": "X2"},
                       {"node_psi": [True, 0]}, {"insertions": [["E", 0]]}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                handle.select({**self.query, **change}, self.frame)
        with self.assertRaisesRegex(ValueError, "positive loop order"):
            handle.select(self.query, {**self.frame, "order": 0})

    def test_rejects_changed_node_or_state_in_lean(self):
        held = raw(moving_plane())
        packet = nov.packet("X0", 1, 3, held)
        source, prefix = nov.lean_source(packet, held)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            verify_stage(folder, "Packet", source, [(prefix, nov.audited_theorems(1))], save_object=True)
            q = self.query
            table = handle.normalization_factors([0, 0, 0], q["node_psi"])
            claim, ns, names = handle.query_source(prefix, q, self.frame, handle.select(q, self.frame), False, table)
            pre = handle.IMPORTS + "import Packet\n"
            verify_stage(folder, "Claim", pre + claim, [(ns, names)])
            for old, new in (("Option.elim' 1 (Option.elim' 0", "Option.elim' 0 (Option.elim' 1"),
                             ("⟨.hyperplane, 0⟩", "⟨.point, 0⟩"),
                             ("| .kappa => 3", "| .kappa => 4"),
                             ("Series := Pi.single (stateIndex j) 1", "Series := 0")):
                self.assertIn(old, claim)
                with self.subTest(forgery=old), self.assertRaisesRegex(ValueError, "Lean rejected Altered"):
                    verify_stage(folder, "Altered", pre + claim.replace(old, new), [(ns, names)])


if __name__ == "__main__":
    unittest.main()

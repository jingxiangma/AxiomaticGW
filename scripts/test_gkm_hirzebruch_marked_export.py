"""Offline controls for the one-marked genus-two exceptional double on F1."""

from collections import Counter
import json
import unittest

from export_gkm_inputs import digest
import gkm_hirzebruch_marked_export as marked
import gkm_novikov_action as exchange
import gkm_semisimple_action as jet
from gkm_stable_locus_replay import fraction


def negate(value):
    if not value["numerator"]:
        raise AssertionError("This mutation requires a nonzero rational function")
    for _, pair in value["numerator"]:
        pair[0] *= -1


class MarkedDouble(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = marked.ARCHIVE.read_bytes()
        cls.request = exchange.request("X1", 3, 2)

    def setUp(self):
        self.packet = jet.decode(self.raw)
        self.rows = {(b, s): row for b, s, row in marked.ordered_rows(self.packet)}

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            marked.validate(json.dumps(self.packet).encode(), self.request)

    def test_support_and_signed_integrals(self):
        self.assertEqual(marked.validate(self.raw, self.request), self.packet)
        self.assertEqual(list(self.rows), [(b, s) for b in (False, True) for s in range(15)])
        self.assertEqual(len({r["id"] for r in self.rows.values()}), 30)
        self.assertEqual(Counter((r["vertex_order"], r["parallel_order"], r["deck_order"])
                                 for r in self.rows.values()),
                         {(1, 1, 1): 16, (2, 1, 1): 4, (1, 2, 1): 4, (1, 1, 2): 6})
        self.assertEqual(sum(len(t) for r in self.rows.values() for t in r["vertex_terms"]), 1092)
        for (reverse, slot), row in self.rows.items():
            p, q = (3, 1) if reverse else (1, 3)
            point = p if slot in (0, 2, 4, 5, 7, 8, 10, 11, 13) else q
            self.assertEqual(row["vertices"][row["marked_vertex"]]["image"], point)
            self.assertEqual(sum(v["genus"] for v in row["vertices"]) + len(row["edges"])
                             + 1 - len(row["vertices"]), 2)
            self.assertEqual([fraction(x) != 0 for x in row["native_integral"]], [True, False, True, False])
        self.assertTrue(all(fraction(x) == 0 for x in self.packet["native_integral"]))

    def test_pins_request_and_same_energy_curve(self):
        with self.assertRaisesRegex(ValueError, "cubic calibration request"):
            marked.validate(self.raw, exchange.request("X1", 2, 2))
        self.packet["class"] = [0, 1]
        self.reject("schema")
        self.packet["class"] = [2, 0]
        self.packet["powers"] = [1]
        self.reject("schema")
        self.packet["powers"] = [0]
        self.packet["source"]["revision"] = "0" * 40
        self.reject("pins")

    def test_rehashed_wrong_genus_placement(self):
        row = self.rows[False, 7]
        row["vertices"][0]["genus"] = 0
        row["vertices"][1]["genus"] = 2
        row["id"] = digest({"target": "X1", "vertices": row["vertices"], "edges": row["edges"]})
        self.packet["loci"].sort(key=lambda r: r["id"])
        self.reject("marked graph")

    def test_swap_symmetries_preserving_denominator(self):
        cycle = self.rows[True, 13]
        cycle["parallel_order"], cycle["vertex_order"] = 1, 2
        self.reject("symmetry")
        cycle["parallel_order"], cycle["vertex_order"] = 2, 1
        double = self.rows[False, 7]
        double["deck_order"], double["vertex_order"] = 1, 2
        self.reject("symmetry")

    def test_changing_half_weight_or_cover_obstruction(self):
        row = self.rows[False, 0]
        flag = row["vertex_factors"][1]["incident_edge_weights"][0]
        negate(flag)
        self.reject("incident_edge_weights")
        negate(flag)
        negate(row["edge_factors"][0])
        self.reject("edge_factors")

    def test_invisible_lower_term(self):
        # No integral can detect this altered degree-zero coefficient on Mbar(2,3).
        terms = self.rows[False, 5]["vertex_terms"][2]
        term = next(t for t in terms if t["hodge"] == [0, 0] and t["flags"] == [0, 0])
        negate(term["coefficient"])
        self.reject("local class coefficient")

    def test_ordered_hodge_pair_and_identical_flags(self):
        terms = self.rows[True, 5]["vertex_terms"][2]
        term = next(t for t in terms if t["hodge"] == [1, 2] and t["flags"] == [0, 1])
        term["hodge"].reverse()
        self.reject("ordered Hodge")
        term["hodge"].reverse()
        term["flags"].reverse()
        self.reject("flag powers")

    def test_losing_an_elliptic_factor(self):
        self.rows[True, 8]["vertex_terms"][1].pop()
        self.reject("Incomplete vertex class")

    def test_unstable_node_and_zero_restriction(self):
        row = self.rows[False, 13]
        scalar = row["vertex_terms"][0][0]["coefficient"]
        negate(scalar)
        self.reject("local class coefficient")
        negate(scalar)
        row["insertions"][1] = row["insertions"][0]
        self.reject("insertions")

    def test_false_integral_after_correct_class(self):
        negate(self.rows[True, 11]["native_integral"][2])
        self.reject("native_integral")


if __name__ == "__main__":
    unittest.main()

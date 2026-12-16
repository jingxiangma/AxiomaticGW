"""Regression tests for the ordered two-marked genus-one 2E archive on F1."""
import copy
from fractions import Fraction
from itertools import product
import os
import subprocess
import sys
import unittest

import check_gkm_hirzebruch_pair as native
from export_gkm_inputs import digest
import gkm_hirzebruch_pair_export as exporter
import gkm_hirzebruch_pair_replay as replay
import gkm_hirzebruch_pair_validation as validation
from gkm_hirzebruch_two import DIRECTORY, FOLDER, serialized
import gkm_semisimple_action as jet
from gkm_stable_locus_replay import fraction


FOLDER_PATH = DIRECTORY / FOLDER
PAIR = FOLDER_PATH / "pair.json"
PAIR_SHA256 = "7424d8e52ad116f93745eab14e2e82f56212551c69f40c4f995c6625ded73138"


def negate(entry):
    if not entry["numerator"]:
        raise AssertionError("Expected a nonzero test coefficient")
    for _, scalar in entry["numerator"]:
        scalar[0] *= -1


class HirzebruchPair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = PAIR.read_bytes()
        cls.request = jet.decode((FOLDER_PATH / "X1.json").read_bytes())["request"]
        packet = jet.decode(cls.raw)
        cls.indices = {(r, i): packet["loci"].index(row)
                       for r, i, row in validation.ordered_rows(packet)}

    def case(self, reverse, slot):
        packet = jet.decode(self.raw)
        return packet, packet["loci"][self.indices[reverse, slot]]

    def reject(self, packet, reason):
        changed = serialized(packet)
        self.assertNotEqual(changed, self.raw)
        with self.assertRaisesRegex(ValueError, reason):
            validation.validate(changed, self.request)

    def test_native_packet(self):
        self.assertEqual(jet.sha(self.raw), PAIR_SHA256)
        packet = validation.validate(self.raw, self.request)
        self.assertEqual(packet, jet.decode(self.raw))
        self.assertEqual(packet["basis"], ["unit", "H", "E1", "pt"])
        self.assertEqual(packet["class"], [2, 0])
        self.assertEqual(packet["powers"], [0, 0])
        rows = list(validation.ordered_rows(packet))
        self.assertEqual([(r, i) for r, i, _ in rows], list(product((False, True), range(20))))
        self.assertEqual(sorted(self.indices.values()), list(range(40)))
        self.assertEqual(sum(len(row["terms"]) for _, _, row in rows), 288)
        lengths = (7, 5, 5, 3, 7, 5, 5, 5, 9, 3, 5, 3, 3, 25, 16, 16, 9, 9, 3, 1)
        ends = "pp pq qp qq pp pq pp qp qq qp pp pq pp pp pq qp qq qq pp pq".split()
        for reverse, i, row in rows:
            p, q = (3, 1) if reverse else (1, 3)
            self.assertEqual(len(row["terms"]), lengths[i])
            symmetry = 2 if i in (0, 1, 2, 3, 13, 18, 19) else 1
            self.assertEqual(row["automorphism_denominator"], symmetry)
            for mark, index in enumerate(row["marked_vertices"], 1):
                vertex = row["vertices"][index]
                self.assertIn(mark, vertex["marks"])
                self.assertEqual(vertex["image"], p if ends[i][mark - 1] == "p" else q)
        # Only unit and E1 restrict nontrivially to this wall. All sixteen totals
        # vanish, even though 160 entries of the forty ordered matrices are nonzero.
        for i, j in product(range(4), repeat=2):
            values = [fraction(row["native_integral"][i][j]) for _, _, row in rows]
            self.assertEqual(sum(v != 0 for v in values), 40 if i in (0, 2) and j in (0, 2) else 0)
            self.assertEqual(sum(values), fraction(packet["native_integral"][i][j]))
            self.assertEqual(sum(values), 0)

    def test_request_and_provenance(self):
        for field, value in (("class", [0, 1]), ("powers", [0, 1]), ("genus", True),
                             ("basis", ["unit", "E1", "H", "pt"]), ("proof_status", "proved"),
                             ("exporter_sha256", "0"*64), ("frame_sha256", "0"*64),
                             ("online_lookup", True), ("source", {})):
            with self.subTest(field=field):
                packet = jet.decode(self.raw)
                packet[field] = value
                self.reject(packet, "schema, pins or request")
        request = copy.deepcopy(self.request)
        request["classes"][-1] = [0, 1]  # same energy, different splitting
        with self.assertRaisesRegex(ValueError, "energy-two calibration"):
            validation.validate(self.raw, request)

    def test_graph_order_and_coverage(self):
        for change in ("order", "duplicate", "omit", "cover", "labels"):
            with self.subTest(change=change):
                packet, row = self.case(True, 3)
                rows = packet["loci"]
                if change == "order":
                    rows[1], rows[2] = rows[2], rows[1]
                elif change == "duplicate":
                    rows[1] = rows[0]
                elif change == "omit":
                    rows.pop()
                else:
                    if change == "cover":
                        row["edges"][0][2] = 1
                    else:
                        row["vertices"][row["marked_vertices"][0]]["marks"].reverse()
                    # Recompute the digest to test geometry independently of a stale key.
                    row["id"] = digest({"target": "X1", "vertices": row["vertices"],
                                        "edges": row["edges"]})
                    rows.sort(key=lambda r: r["id"])
                self.reject(packet, "locus count" if change == "omit" else "Changed graph")

    def test_one_mark_on_each_end(self):
        for change in ("marking", "restrictions", "transpose"):
            with self.subTest(change=change):
                packet, row = self.case(True, 14)
                matrix = row["native_integral"]
                self.assertNotEqual(fraction(matrix[0][2]), fraction(matrix[2][0]))
                if change == "marking":
                    row["marked_vertices"].reverse()
                    self.reject(packet, "ordered labels")
                else:
                    row["native_integral"] = [list(column) for column in zip(*matrix)]
                    if change == "restrictions":
                        row["insertions"].reverse()
                    error = "ordered restrictions" if change == "restrictions" else "locus matrix"
                    self.reject(packet, error)

    def test_ordered_lower_terms(self):
        # These lower-degree terms do not affect any integrated entry.
        for slot, index in ((8, 0), (13, 15), (18, 0)):
            with self.subTest(slot=slot):
                packet, row = self.case(False, slot)
                term = row["terms"][index]
                self.assertEqual(term["hodge"], int(slot == 13))
                self.assertFalse(any(sum(powers) for powers in term["flags"]))
                negate(term["coefficient"])
                self.reject(packet, "smoothing coefficient")
        packet, row = self.case(True, 14)
        terms = row["terms"]
        terms.pop(0)
        self.reject(packet, "Incomplete raw class")
        packet, row = self.case(False, 8)
        left, right = row["terms"][3], row["terms"][6]
        self.assertEqual(left["coefficient"], right["coefficient"])
        self.assertNotEqual(left["flags"], right["flags"])
        left["flags"], right["flags"] = right["flags"], left["flags"]
        self.reject(packet, "ordered flag powers")

    def test_symmetry_and_moving_factors(self):
        for reverse, slot in ((True, 3), (False, 13), (True, 14), (False, 19)):
            with self.subTest(slot=slot):
                packet, row = self.case(reverse, slot)
                row["automorphism_denominator"] = 3 - row["automorphism_denominator"]
                self.reject(packet, "symmetry")
        packet, row = self.case(False, 19)
        for factor in row["edge_factors"]:  # sign flips leave the edge product unchanged
            negate(factor)
        self.reject(packet, "edge_factors")
        packet, row = self.case(True, 14)
        for vertex in row["vertex_factors"]:
            for weight in vertex["incident_edge_weights"]:
                negate(weight)
        self.reject(packet, "incident_edge_weights")

    def test_zero_entries_and_totals(self):
        packet, row = self.case(True, 14)
        row["insertions"][0][1] = row["insertions"][0][0]
        self.reject(packet, "ordered restrictions")
        for total in (False, True):
            with self.subTest(total=total):
                packet, row = self.case(True, 14)
                matrix = (packet if total else row)["native_integral"]
                self.assertEqual(fraction(matrix[1][2]), 0)
                matrix[1][2] = row["native_integral"][0][0]
                self.reject(packet, "total matrix" if total else "locus matrix")

    def test_pair_replay_rejects_changed_inputs(self):
        cal = (FOLDER_PATH / "X1.json").read_bytes()
        with self.assertRaisesRegex(ValueError, "calibration digest"):
            replay.prepare(cal + b" ", self.raw, calibration_sha256=jet.sha(cal))
        with self.assertRaisesRegex(ValueError, "archive digest"):
            replay.prepare(cal, self.raw + b" ", archive_sha256=PAIR_SHA256)
        with self.assertRaisesRegex(ValueError, "new output directory"):
            replay.replay(cal, self.raw, PAIR)
        other = jet.decode(self.raw)
        other["class"] = [0, 1]
        raw = serialized(other)
        with self.assertRaisesRegex(ValueError, "request"):
            replay.prepare(cal, raw, archive_sha256=jet.sha(raw))

    def test_original_moments(self):
        self.assertEqual(native._elliptic24(0, [1, 1, 1, 1]), 6)
        self.assertEqual(native._elliptic24(1, [0, 1, 1, 1]), 6)
        self.assertEqual(native._elliptic24(0, [0, 0, 2]), 0)
        # One moving tip, with the second power acting by the opposite character.
        terms = [(0, [[], [], [1]], Fraction(1))]
        self.assertEqual(native._predict(terms, False, 6, ("elliptic", -2), (1, 3)), Fraction(-1, 3))
        # At a four-point rational center, a positive old power can use up the entire degree.
        terms = [(0, [[0, 0], [1, 0]], Fraction(3))]
        self.assertEqual(native._predict(terms, False, 18, ("four", "four"), (1, 0)), 3)
        self.assertEqual(native._predict(terms, True, 18, ("four", "four"), (1, 0)), 0)

    def test_ordered_claim(self):
        cal = (FOLDER_PATH / "X1.json").read_bytes()
        q = {"schema_version": 1, "target": "X1", "class": [2, 0], "genus": 1,
             "insertions": [["unit", 2], ["E1", 1]]}
        raw = serialized(q)
        stages, report = replay.prepare(cal, self.raw, query=raw, query_sha256=jet.sha(raw), claim="1/24")
        item = report["requested"]
        self.assertNotIn("kernel_checked", report)
        self.assertEqual((item["query"], item["query_sha256"], item["ordinary_value"]), (q, jet.sha(raw), [1, 24]))
        _, source, [(owner, names)] = stages[-1]
        self.assertEqual(item["declarations"], [owner + "." + n for n in names[-3:]])
        for name in item["declarations"]:
            self.assertIn("#print axioms " + name, source)
        self.assertIn("⟨1, ![2, 0], [⟨.unit, 2⟩, ⟨.exceptional 0, 1⟩]⟩", source)
        self.assertIn("(Pi.single 0 1) (Pi.single 2 1) ![2, 1]", source)
        self.assertIn("Finset.univ.toList b3 ![2, 1] 0 ![Pi.single 0 1, Pi.single 2 1]", source)
        for key, value in (("target", "X2"), ("class", [0, 1]), ("genus", True), ("genus", 2),
                           ("schema_version", True), ("extra", 1), ("insertions", [["pt", 0]]),
                           ("insertions", [["unit", 2], ["E1", False]])):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                replay.bind_claim(serialized({**q, key: value}), None, "1/24", report["basis"], owner)
        with self.assertRaisesRegex(ValueError, "query digest"):
            replay.bind_claim(serialized({**q, "insertions": q["insertions"][::-1]}),
                              jet.sha(raw), "1/24", report["basis"], owner)
        for bad in (None, 1.0, "1/0", "0.5", "1/24) + 1"):
            with self.assertRaises(ValueError):
                replay.bind_claim(raw, None, bad, report["basis"], owner)

    def test_pair_replay_sources(self):
        cal = (FOLDER_PATH / "X1.json").read_bytes()
        stages, report = replay.prepare(cal, self.raw, calibration_sha256=jet.sha(cal),
                                        archive_sha256=PAIR_SHA256)
        self.assertEqual([s[0] for s in stages], ["Hirzebruch", "PairLoci", "PairDegrees", "Pair"])
        self.assertEqual(report["geometric_applicability"], "required")
        self.assertEqual((report["class"], report["powers"]), ([2, 0], [0, 0]))
        self.assertNotIn("kernel_checked", report)
        names = set()
        for module, source, audits in stages:
            self.assertEqual(jet.sha(source.encode()), report["lean_sha256"][module + ".lean"])
            for owner, checks in audits:
                for theorem in checks:
                    self.assertIn(f"#print axioms {owner}.{theorem}", source)
                    names.add(f"{owner}.{theorem}")
        self.assertIn(PAIR_SHA256, stages[1][1])
        self.assertTrue({"pair_wall", "double_off", "double_columns", "pair_psi_zero",
                         "raw_terms", "normalized", "insertions", "total_zero", "all_query",
                         "all_class", "imported_integrals", "multiplicities", "matrix_entries",
                         "from_expansion", "two_exceptional_psi"} <= {n.split(".")[-1] for n in names})
        for key in ("primary_class", "ordinary_specialization", "support", "multiplicities",
                    "matrix_entries", "matrix_sum", "graph_leading", "graph_terms",
                    "two_exceptional_psi", "term_degree",
                    "locus_degree", "raw_class"):
            self.assertIn(report[key], names)
        self.assertIn(report["all_powers"]["raw_descendants"], names)
        self.assertIn("TwoMarked.scalarTerm terms ins", stages[2][1])
        self.assertIn("TwoMarked.integrate_pushRow L terms raw_terms", stages[-1][1])
        self.assertIn("TwoMarked.transferFromPrimary G H allCalibration", stages[-1][1])
        for name in ("graph_tips", "source_transfer", "source_class", "source_integrals", "source_query",
                     "source_import", "imported_query"):
            self.assertTrue(report["all_powers"][name].endswith("." + name))
        self.assertIn("TwoMarked.source_transfer G L terms ins raw_terms insertions x y H hL a b", stages[-1][1])
        query = stages[-1][1].split("theorem source_query ")[1].split("include hL in")[0]
        self.assertIn("TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins", query)
        self.assertIn("(Pi.single j 1) (Pi.single l 1) ![a, b]", query)
        self.assertIn("SurfaceGenusOne.queryValue? (⟨1, b3,", query)
        self.assertIn("TwoMarked.powerRow_tips G.forget G.sep G.irr G.psi terms", stages[-1][1])
        imported = stages[-1][1].split("theorem imported_query ")[1]
        self.assertIn("CurveClassCohFT.reduce D F.inBasis cal", imported)
        self.assertIn("Finset.univ.toList b3 ![a, b] 0 ![Pi.single j 1, Pi.single l 1]", imported)
        for key, theorem in report["all_powers"].items():
            if key != "powers":
                self.assertIn(theorem, names)

    @unittest.skipUnless(os.environ.get("GKM_PRODUCER"), "Set GKM_PRODUCER under Sage Python")
    def test_live_export(self):
        subprocess.run([sys.executable, "-B", exporter.__file__,
                        "--producer", os.environ["GKM_PRODUCER"], "--output", PAIR, "--check"],
                       check=True)
        self.assertEqual(PAIR.read_bytes(), self.raw)


if __name__ == "__main__":
    unittest.main()

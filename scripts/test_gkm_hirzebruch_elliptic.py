"""Check the unintegrated one-marked F1 localization data at twice the exceptional curve."""
import copy
import unittest

from export_gkm_inputs import digest
import gkm_hirzebruch_elliptic_replay as replay
import gkm_hirzebruch_elliptic_validation as validation
import gkm_semisimple_action as jet
from gkm_hirzebruch_two import DIRECTORY, FOLDER, serialized
from gkm_stable_locus_replay import fraction


def negate(entry):
    if not entry["numerator"]:
        raise AssertionError("The test requires a nonzero coefficient")
    for _, q in entry["numerator"]:
        q[0] *= -1


def relabel(packet, row):
    """Rebind a changed graph to its own ID so stale digests cannot mask bad geometry."""
    row["id"] = digest({"target": packet["target"], "vertices": row["vertices"], "edges": row["edges"]})
    packet["loci"].sort(key=lambda r: r["id"])


class HirzebruchElliptic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = DIRECTORY / FOLDER
        cls.request = jet.decode((folder / "X1.json").read_bytes())["request"]
        cls.raw = (folder / "elliptic.json").read_bytes()
        rows = jet.decode(cls.raw)["loci"]
        cls.double = next(i for i, r in enumerate(rows)
                          if len(r["edges"]) == 1 and r["vertices"][r["marked_vertex"]]["genus"])
        cls.center = next(i for i, r in enumerate(rows) if len(r["terms"]) == 16)
        cls.leaf = next(i for i, r in enumerate(rows) if len(r["terms"]) == 9)
        cls.parallel = next(i for i, r in enumerate(rows) if r["edges"] == [[0, 1, 1], [0, 1, 1]])

    def reject(self, packet):
        raw = serialized(packet)
        self.assertNotEqual(raw, self.raw)
        with self.assertRaises(ValueError):
            validation.validate(raw, self.request)

    def test_replay_pins_and_same_energy_substitution(self):
        cal = (DIRECTORY / FOLDER / "X1.json").read_bytes()
        with self.assertRaisesRegex(ValueError, "calibration digest"):
            replay.prepare(cal + b" ", self.raw, calibration_sha256=jet.sha(cal))
        with self.assertRaisesRegex(ValueError, "archive digest"):
            replay.prepare(cal, self.raw + b" ", archive_sha256=jet.sha(self.raw))
        other = jet.decode(self.raw)
        other["class"] = [0, 1]
        raw = serialized(other)
        with self.assertRaisesRegex(ValueError, "request"):
            replay.prepare(cal, raw, archive_sha256=jet.sha(raw))

    def test_replay_sources(self):
        cal = (DIRECTORY / FOLDER / "X1.json").read_bytes()
        stages, report = replay.prepare(cal, self.raw, archive_sha256=jet.sha(self.raw),
                                        calibration_sha256=jet.sha(cal))
        self.assertNotIn("kernel_checked", report)
        self.assertEqual(report["geometric_applicability"], "required")
        self.assertEqual(report["powers"], [0])
        self.assertEqual(report["derived_first_cotangent"]["powers"], [1])
        self.assertEqual(report["measured"]["powers"], [0, 1, 2, 3])
        self.assertEqual(report["all_powers"]["powers"], "all nonnegative integers")
        self.assertEqual([name for name, _, _ in stages], ["Hirzebruch", "Loci", "OneDegrees", "Elliptic"])
        names = set()
        for module, source, audits in stages:
            self.assertEqual(jet.sha(source.encode()), report["lean_sha256"][module + ".lean"])
            for owner, checks in audits:
                for theorem in checks:
                    self.assertIn(f"#print axioms {owner}.{theorem}", source)
                    names.add(f"{owner}.{theorem}")
        self.assertIn(jet.sha(self.raw), stages[1][1])
        self.assertTrue({"raw_terms", "unique_support", "insertions", "double_trace_zero",
                         "double_psi_zero", "imported_first"} <= {n.split(".")[-1] for n in names})
        for key in ("primary_class", "ordinary_specialization", "imports", "multiplicities",
                    "matrix_entries", "matrix_sum", "graph_leading", "graph_terms",
                    "term_degree", "locus_degree", "raw_class"):
            self.assertIn(report[key], names)
        for key in ("comparison", "imports"):
            self.assertIn(report["derived_first_cotangent"][key], names)
        for group in ("measured", "all_powers"):
            for key, theorem in report[group].items():
                if key != "powers":
                    self.assertIn(theorem, names)
        self.assertIn(report["all_powers"]["raw_descendants"], names)
        self.assertIn("OneMarked.scalarTerm terms ins", stages[2][1])
        bridge = stages[-1][1]
        for fragment in ("OneMarked.integrate_pushRow G terms raw_terms",
                         "OneMarked.powerClass U N ψ terms ins a m", "theorem all_query (m : ℕ) (j : Fin 4)",
                         "stableArity Z ψ I allCalibration (by decide) b3 double_mem",
                         "SurfaceGenusOne.queryValue? (rayQuery m j)",
                         "TwoPoint.pairedNative? seed n = some (doubleFixed n)",
                         "allCalibration_specializes k hk b hb hn i j",
                         "law : TailEquations cal", "TailEquations.lowered cal law he hb B"):
            self.assertIn(fragment, bridge)
        self.assertIn("anticanonical equations", " ".join(report["geometric_inputs"]))

    def test_replay_preserves_inputs(self):
        cal = (DIRECTORY / FOLDER / "X1.json").read_bytes()
        with self.assertRaisesRegex(ValueError, "new output directory"):
            replay.replay(cal, self.raw, DIRECTORY / FOLDER / "elliptic.json")
        self.assertEqual((DIRECTORY / FOLDER / "elliptic.json").read_bytes(), self.raw)

    def test_native_packet(self):
        self.assertEqual(jet.sha(self.raw),
                         "a9145a72e53bf28539b736541da6a9f916e06d7a1a8ffff3913efcb5157b7ba1")
        data = validation.validate(self.raw, self.request)
        self.assertEqual(data, jet.decode(self.raw))
        self.assertEqual(data["class"], [2, 0])
        self.assertEqual(data["basis"], ["unit", "H", "E1", "pt"])
        self.assertEqual(len(data["loci"]), 16)
        self.assertEqual(sum(len(r["terms"]) for r in data["loci"]), 90)
        ordered = list(validation.ordered_rows(data))
        self.assertEqual([(rev, slot) for rev, slot, _ in ordered],
                         [(rev, slot) for rev in (False, True) for slot in range(8)])
        self.assertCountEqual([row["id"] for _, _, row in ordered], [r["id"] for r in data["loci"]])
        # The moving curve starts at the elliptic vertex, or the marked vertex on a cycle.
        for reverse, slot, row in ordered:
            anchor = next((v for v in row["vertices"] if v["genus"]), row["vertices"][row["marked_vertex"]])
            self.assertEqual(anchor["image"], 3 if reverse else 1)
            self.assertEqual(len(row["terms"]), (5, 3, 5, 3, 3, 16, 9, 1)[slot])
        for i, total in enumerate(data["native_integral"]):
            values = [fraction(r["native_integral"][i]) for r in data["loci"]]
            self.assertEqual(sum(v != 0 for v in values), 16 if i in (0, 2) else 0)
            self.assertEqual(sum(values), fraction(total))
            self.assertEqual(fraction(total), 0)

    def test_pin_and_query(self):
        for field, value in (("schema_version", True), ("proof_status", "proved"),
                             ("frame_sha256", "0"*64), ("exporter_sha256", "0"*64),
                             ("online_lookup", True), ("source", {}), ("admcycles", "0"),
                             ("target", "X2"), ("genus", 0), ("class", [0, 1]), ("powers", [1]),
                             ("basis", ["unit", "E1", "H", "pt"]), ("extra", 1)):
            with self.subTest(field=field):
                data = jet.decode(self.raw)
                data[field] = value
                self.reject(data)
        with self.assertRaises(ValueError):
            validation.validate(b'{"target":"X1",' + self.raw[1:], self.request)

    def test_same_energy_is_not_same_request(self):
        for field in ("classes", "energy_weights", "curve_generators", "points", "euler", "source"):
            with self.subTest(field=field):
                req = copy.deepcopy(self.request)
                if field == "classes":
                    # Replace 2E by a second copy of F. Only 2E has the interior split E + E.
                    req[field][-1] = [0, 1]
                elif field == "source":
                    req[field]["producer"]["revision"] = "0"*40
                else:
                    req[field].reverse()
                with self.assertRaisesRegex(ValueError, "energy-two calibration request"):
                    validation.validate(self.raw, req)

    def test_native_inventory(self):
        for change in ("order", "duplicate", "count", "cover", "split", "marked"):
            with self.subTest(change=change):
                data = jet.decode(self.raw)
                rows = data["loci"]
                if change == "order":
                    rows.reverse()
                elif change == "duplicate":
                    rows[1] = rows[0]
                elif change == "count":
                    data["native_count"] -= 1
                elif change == "marked":
                    rows[self.double]["marked_vertex"] = 0
                else:
                    row = rows[self.double if change == "cover" else self.center]
                    row["edges"][0][2] = 1 if change == "cover" else 2
                    relabel(data, row)
                self.reject(data)

    def test_lower_degree_and_equal_weight_flags(self):
        # None of these changes affects the top integral. The two Mbar(1,3)
        # terms with flag powers (0,1) and (1,0) even have equal coefficients.
        for change in ("fundamental", "hodge", "omit", "duplicate_flags", "denominator"):
            with self.subTest(change=change):
                data = jet.decode(self.raw)
                terms = data["loci"][self.center]["terms"]
                if change in ("fundamental", "hodge"):
                    profile = (0, [1, 1]) if change == "fundamental" else (1, [0, 0])
                    term = next(t for t in terms if (t["hodge"], t["flags"]) == profile)
                    negate(term["coefficient"])
                elif change == "omit":
                    terms.pop(0)
                elif change == "duplicate_flags":
                    terms[1]["flags"].reverse()
                else:
                    terms[0]["coefficient"]["denominator"] = []
                self.reject(data)

    def test_local_factors_preserving_products(self):
        for field in ("edge_factors", "tangent_normalization", "source_factor", "incident_edge_weights",
                      "target_weights", "products"):
            with self.subTest(field=field):
                data = jet.decode(self.raw)
                row = data["loci"][self.center]
                if field == "edge_factors":
                    for q in row[field]:
                        negate(q)
                elif field == "products":
                    negate(row["edge_contribution"])
                    negate(row["tangent_normalization"])
                elif field == "target_weights":
                    row["vertex_factors"][0][field].reverse()
                elif field == "incident_edge_weights":
                    # Reverse both ends of each flag, preserving their opposite signs.
                    for vertex in row["vertex_factors"]:
                        for q in vertex[field]:
                            negate(q)
                else:
                    for vertex in row["vertex_factors"][:2]:
                        negate(vertex[field])
                self.reject(data)

    def test_deck_leaf_and_parallel_symmetries(self):
        for index, expected in ((self.double, 2), (self.center, 2), (self.leaf, 1), (self.parallel, 2)):
            with self.subTest(index=index):
                data = jet.decode(self.raw)
                row = data["loci"][index]
                self.assertEqual(row["automorphism_denominator"], expected)
                row["automorphism_denominator"] = 3 - expected
                self.reject(data)

    def test_integrals_and_marked_restrictions(self):
        for change in ("swap", "zero_restriction", "cycle", "total"):
            with self.subTest(change=change):
                data = jet.decode(self.raw)
                rows = data["loci"]
                if change == "swap":
                    left, right = rows[self.double], rows[self.parallel]
                    key = "native_integral"
                    left[key], right[key] = right[key], left[key]
                elif change == "zero_restriction":
                    rows[self.leaf]["insertions"][1] = rows[self.leaf]["insertions"][0]
                elif change == "cycle":
                    negate(rows[self.parallel]["terms"][0]["coefficient"])
                else:
                    data["native_integral"][0] = rows[self.double]["native_integral"][0]
                self.reject(data)


if __name__ == "__main__":
    unittest.main()

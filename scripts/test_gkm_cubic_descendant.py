"""Fast checks for native cubic packet binding and the exact scope of the query receipt."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import gkm_novikov_action as nov
import gkm_packet_descendant as descendant
import gkm_primitive_cubic as cubic
import gkm_primitive_cubic_query as moment
import gkm_semisimple_action as jet
from test_gkm_primitive_cubic import PINS


def unmarked(frame):
    return {"target": frame["target"], "genus": 2, "class": [0] * len(frame["curve_generators"]),
            "insertions": []}


class CubicDescendant(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = {target: cubic.calibration(target) for target in PINS}

    def test_binds_submitted_coefficients_and_audits(self):
        for target, source in self.sources.items():
            with self.subTest(target=target):
                held = cubic.serialized(source)
                self.assertEqual(jet.sha(held), PINS[target])
                energy = cubic.ENERGY[target]
                report = nov.packet(target, 3, energy, held)
                # Present a zero entry as 0/173. Rebuilding the submitted tables
                # from the mathematically equal held rows would lose this witness.
                term = [[0, 0], [173, 1]]
                report["rows"][1]["r_matrix"][3][0][0].update(
                    denominator=[term], denominator_nonzero_term=term)
                raw = cubic.serialized(report)
                packet = nov.check(raw, target, 3, energy, held)
                lean, owner, module, stages, proof = descendant.packet_proof(
                    target, raw, packet, held, source["request"], native_cubic=True)
                self.assertEqual(module, "GWNativeCubic_" + jet.sha(raw)[:16])
                (stage, text, audits), = stages
                self.assertEqual((stage, text), (module, lean))
                self.assertRegex(text, r"private def (factor\d+) : Coefficient := \(173\)[\s\S]*\(0\) / \(\1\)")
                (prefix, names), = audits
                self.assertEqual(prefix, owner)
                self.assertEqual(proof["geometric_comparison"], "required")
                for name in ("native_cubic_transport", "native_cubic_connection",
                             "native_cubic_moment", "native_genusTwoHodge"):
                    self.assertEqual(proof[name], owner + "." + name)
                    self.assertIn(name, names)
                for name in names:
                    self.assertEqual(lean.count(f"#print axioms {owner}.{name}\n"), 1)
                self.assertNotIn("unmarked_ordinary_value", proof)
                self.assertNotIn("native_surface_class", proof)

    def test_unmarked_receipt_scope(self):
        for target, source in self.sources.items():
            frame = source["request"]
            query = unmarked(frame)
            selected = descendant.select(query, frame)
            self.assertEqual(selected["dimension"], 3)
            _, ns = descendant.query_source("Packet", query, frame, selected)
            imports, lean, receipt = descendant.cubic_query_extension(query, ns)
            self.assertIn("import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDescendant", imports)
            self.assertEqual(receipt, {"unmarked_specialization": ns + ".unmarked_specialization",
                                       "unmarked_ordinary_value": [0, 1]})
            self.assertIn("native_genusTwoHodge B insertions", lean)
            self.assertIn(f"#print axioms {ns}.unmarked_specialization", lean)
            changes = [{"genus": 1}, {"insertions": [["unit", 0]]},
                       {"genus": 1, "insertions": [["H", 1]]}]
            changes.extend({"class": beta} for beta in frame["classes"] if any(beta))
            for change in changes:
                with self.subTest(target=target, change=change):
                    self.assertEqual(descendant.cubic_query_extension({**query, **change}, ns), ("", "", {}))

    def test_first_moment_request_binding(self):
        namespaces = set()
        for target, source in self.sources.items():
            frame = source["request"]
            for row, beta in enumerate(frame["classes"]):
                if not any(beta):
                    continue
                for state, label in enumerate(frame["surface_basis"]):
                    with self.subTest(target=target, beta=beta, label=label):
                        query = {**unmarked(frame), "class": beta, "insertions": [[label, 1]]}
                        with self.assertRaisesRegex(ValueError, "stable dimension"):
                            descendant.select(query, frame)
                        selected = descendant.select(query, frame, require_full_order=False)
                        self.assertEqual(selected["dimension"], 4)
                        lean, ns, receipt = moment.query_source("Packet", query, frame, selected)
                        self.assertNotIn(ns, namespaces)
                        namespaces.add(ns)
                        self.assertIn(f"def curve : X.Curve := b{row}\n", lean)
                        # In X2, row b1 is direction 2 and b3 is direction 0.
                        self.assertIn(f"count X) := ⟨{beta.index(1)}, by decide⟩", lean)
                        self.assertIn(f"Index X := ⟨{state}, by decide⟩", lean)
                        self.assertIn(f"[⟨{descendant.LABELS[label]}, 1⟩]", lean)
                        self.assertIn("native_cubic_transport directionIndex", lean)
                        self.assertIn("PrimitiveCubicAction.specializes", lean)
                        self.assertIn("PrimitiveCubicAction.Moments X F P I", lean)
                        self.assertNotIn("hact : I.integrate", lean)
                        self.assertEqual(receipt["ordinary_comparison"], ns + ".packet_invariant")
                        self.assertEqual(receipt["reduction_of_action_comparison"], ns + ".ordinary_comparison")
                        self.assertEqual(receipt["positive_class_comparison"],
                                         "conditional_on_virtual_localization_through_codimension_three")
                        comparison = lean.split("theorem class_comparison", 1)[1]
                        self.assertIn("G.comparison dir (Pi.single stateIndex 1)", comparison)
                        self.assertIn("rw [G.pairing, Matrix.mulVec_single_one]", comparison)
                        self.assertIn("rw [request_binding.2] at hlocal", comparison)
                        self.assertIn("G.specializes dir _ cal hlocal", comparison)
                        self.assertNotIn("hclass", comparison)
                        self.assertNotIn("PrimitiveCubicAction.Moments", comparison)
                        self.assertEqual(receipt["virtual_localization"], "required_through_codimension_three")
                        self.assertEqual(receipt["localization_action_comparison"], ns + ".class_comparison")
                        self.assertEqual(receipt["packet_graph"], ns + ".packet_graph")
                        self.assertEqual(receipt["packet_entries"], ns + ".packet_entries")
                        self.assertEqual(receipt["packet_decomposition"], ns + ".packet_decomposition")
                        self.assertEqual(receipt["packet_reduction"], ns + ".packet_reduction")
                        for name in ("submitted_graph", "packet_truncated", "packet_calibration",
                                     "packet_first", "packet_invariant"):
                            self.assertEqual(receipt[name], ns + "." + name)
                        proof = comparison.split("theorem packet_truncated", 1)[1]
                        proof, rest = proof.split("theorem packet_calibration", 1)
                        self.assertIn("GiventalKappaRealization.Laws A G.elliptic.forget", proof)
                        self.assertIn("MarkedProjectorComparison.Compatible G (A 2 (Fin 1))", proof)
                        self.assertNotIn("PrimitiveCubicMarkedPrecision.full", comparison)
                        self.assertIn("frameCertified.surfaceClass certified curve retained", proof)
                        self.assertIn("((C.H 2 (Fin 1)).degree 4).mkQ (G.localized dir", proof)
                        self.assertIn("PrimitiveCubicClassClosure.truncated_of_strata X directionIndex stateIndex", proof)
                        self.assertNotIn("hlocal", proof)
                        self.assertNotIn("hact", proof)
                        self.assertIn("PrimitiveCubicCalibration.calibration X directionIndex", rest)
                        self.assertIn("PrimitiveCubicCalibration.first_specializes X directionIndex", rest)
                        self.assertNotIn("GromovWittenTheory Coefficient", lean)
                        invariant = rest.split("theorem packet_invariant", 1)[1].split("theorem native_terms", 1)[0]
                        self.assertIn("Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups)", invariant)
                        self.assertIn("K : RationalTailIntersection W T G.single.psi", invariant)
                        self.assertIn("B : PrimitiveCubicDescendant.BaseChange", invariant)
                        self.assertIn("hlocal : F.omega", invariant)
                        self.assertIn("G.localized dir (Pi.single stateIndex 1)", invariant)
                        self.assertIn("Specializes (I.integrate", invariant)
                        self.assertIn("M.invariant G.single.integration", invariant)
                        self.assertEqual(receipt["ordinary_inputs"],
                                         ["regular_virtual_class_base_change", "ordinary_rational_tail_law"])
                        self.assertIn("PrimitiveCubicDescendant.invariant_of_top X directionIndex stateIndex", invariant)
                        self.assertIn("MarkedProjectorComparison.through_three G L hA", invariant)
                        self.assertEqual(receipt["class_inputs"],
                                         ["stable_curve_laws", "constant_map_geometry",
                                          "elliptic_top_detection", "rational_strata_base_change_through_three"])
                        self.assertIn("(packet_decomposition Z).trans", lean)
                        self.assertIn("PrimitiveCubicMarkedReduction.reduction X directionIndex "
                                      "stateIndex Z P h hZ", lean)
                        self.assertIn("(hZ : Z.LegPsiCompatible P h)", lean)
                        self.assertIn("frameCertified.surfaceClass certified curve retained 2 Z", lean)
                        self.assertIn("(packet_graph Z).trans", lean)
                        self.assertIn("PrimitiveCubicGraphVariation.decomposition X directionIndex "
                                      "(fun _ ↦ stateIndex) Z", lean)
                        self.assertIn("native_loop native_translation native_forward directionIndex stateIndex Z", lean)
                        self.assertIn("PrimitiveCubicImported.Entries X (P := P) certified stateIndex", lean)
                        self.assertEqual(receipt["graph_action_comparison"], "conditional_through_codimension_three")
                        self.assertEqual(receipt["native_terms"], ns + ".native_terms")
                        self.assertIn("PrimitiveCubicTermwise.resolution G dir (Pi.single stateIndex 1)", comparison)
                        self.assertIn("PrimitiveCubicMomentReplay.slot X t b g", comparison)
                        self.assertIn("piece t h b g) = z ∧ z ≠ 0", comparison)
                        self.assertEqual(receipt["localized_moment"], ns + ".localized_moment")
                        self.assertEqual(receipt["ordinary_of_localization"], ns + ".ordinary_of_localization")
                        self.assertEqual(receipt["moment_prediction"], ns + ".value")
                        self.assertEqual(receipt["ordinary_scope"], "conditional_stable_map_specialization")
                        self.assertEqual(receipt["projector_archive_sha256"], jet.sha(moment.replay.REPORT.read_bytes()))
                        self.assertNotIn("unmarked_ordinary_value", receipt)
                        self.assertNotIn("descendant_expression", receipt)
                        for name in moment.AUDITS:
                            self.assertEqual(lean.count(f"#print axioms {ns}.{name}\n"), 1)
        self.assertEqual(len(namespaces), 22)

    def test_higher_powers_bind_the_original_query_and_bounded_tails(self):
        names = set()
        for source in self.sources.values():
            frame = source["request"]
            for beta in frame["classes"]:
                if not any(beta):
                    continue
                for power, tails in ((2, [1, 2]), (3, [1, 2, 3]), (9, [5, 6, 7, 8, 9])):
                    for label in frame["surface_basis"]:
                        query = {**unmarked(frame), "class": beta, "insertions": [[label, power]]}
                        selected = descendant.select(query, frame, require_full_order=False)
                        text, ns, receipt = moment.power_source("Packet", query, frame, selected)
                        self.assertNotIn(ns, names)
                        names.add(ns)
                        self.assertEqual(receipt["tail_orders"], tails)
                        self.assertEqual(receipt["ordinary_comparison"], ns + ".packet_checked_of_wdvv")
                        self.assertEqual(receipt["calibration_derivation"],
                                         "AxiomaticGW.SurfaceDescendant.reconstructedCalibrationMatrix_eq")
                        derived = text.split("theorem packet_checked_of_wdvv", 1)[1]
                        self.assertNotIn("(hcal :", derived)
                        self.assertIn("have hcal := SurfaceDescendant.reconstructedCalibrationMatrix_eq", derived)
                        self.assertEqual("(hEzero :" in derived, query["target"] != "X0")
                        self.assertIn(f"[⟨{descendant.LABELS[label]}, {power}⟩]", text)
                        self.assertIn("request.checkedEval U = some z", text)
                        self.assertIn(f"PrimitiveCubicPowers.checked X stateIndex U curve {power}", text)
                        self.assertIn("PrimitiveCubicPowers.invariant X directionIndex stateIndex", text)
                        self.assertIn("PrimitiveCubicTailColumns.entry X directionIndex", text)
                        self.assertIn("ordinary_calibration_from_wdvv", receipt["ordinary_inputs"])
                        self.assertIn("PrimitiveCubicSubmitted.value_eq_submitted X directionIndex stateIndex", text)
                        self.assertIn("native_translation native_forward F P I G A L hA", text)
                        self.assertIn("Specializes (PrimitiveCubicSubmitted.value X directionIndex stateIndex "
                                      "frameCertified certified", derived)
                        self.assertIn(f"P I (A 2 (Fin 1)) {power}) z", derived)
                        self.assertIn("rw [← submitted_value F P I G A L hA]", derived)
                        self.assertNotIn("cubic_moment_value", receipt)
                        self.assertNotIn("projector_archive_sha256", receipt)
                        for name in moment.POWER_AUDITS:
                            self.assertEqual(text.count(f"#print axioms {ns}.{name}\n"), 1)
                            self.assertEqual(receipt[name], ns + "." + name)
        self.assertEqual(len(names), 66)

    def test_nonzero_comparison_requires_exact_query(self):
        import gkm_nonzero_descendants as nonzero

        for target, (beta, label) in nonzero.CASES.items():
            query = {"genus": 2, "target": target, "class": beta, "insertions": [[label, 3]]}
            nonzero.require_case(query)
            for change in ({"genus": 1}, {"insertions": [[label, 1]]}, {"insertions": [["H", 3]]},
                           {"class": [0, 1, 0] if target == "X2" else [0] * len(beta)}):
                with self.assertRaisesRegex(ValueError, "frozen nonzero"):
                    nonzero.require_case({**query, **change})

    def test_submitted_two_point_operators(self):
        import gkm_calibration_operators as operators

        self.assertEqual(operators.emit(), operators.OUTPUT.read_text())
        for path, read in ((operators.FIRST, operators.read_first), (operators.HIGHER, operators.read_higher)):
            report = json.loads(path.read_bytes())
            for target in PINS:
                original = next(c for c in report["cases"] if c["target"] == target and sum(c["class"]) == 1)
                for fault in ("basis", "power", "character"):
                    with self.subTest(source=path.name, target=target, fault=fault):
                        changed = deepcopy(original)
                        if fault == "basis":
                            changed["basis"].reverse()
                        elif fault == "power":
                            changed["tail_psi_power"] += 1
                        else:
                            # This perturbation is invisible to the ordinary specialization.
                            entry = changed["operator_equivariant"][0][0]
                            self.assertEqual(entry["numerator"], [])
                            entry["numerator"] = [[[1, 0], [1, 1]]]
                        cases = [changed if c is original else c for c in report["cases"]]
                        with self.assertRaises(ValueError):
                            read(json.dumps({**report, "cases": cases}).encode())

    def test_native_operator_report_pins(self):
        import gkm_calibration_operators as operators
        import gkm_nonzero_descendants as nonzero

        query = {"genus": 2, "target": "X0", "class": [1], "insertions": [["pt", 3]]}
        for step in ("first", "higher"):
            with patch.object(operators, step.upper()) as path:
                path.read_bytes.return_value = b"{}"
                with self.assertRaisesRegex(ValueError, f"Changed {step} two-point archive"):
                    nonzero._received_operators(query)

    def test_nonzero_shares_the_ordinary_geometric_inputs(self):
        import gkm_nonzero_descendants as nonzero

        for target, (beta, label) in nonzero.CASES.items():
            request = {"genus": 2, "target": target, "class": beta, "insertions": [[label, 3]]}
            answer = {"query": request, "geometric_theorem": "Ordinary.geometric",
                      "ordinary_rational": [-1, 240] if target == "X0" else [13, 2880]}
            source = nonzero._compose("Packet", answer)
            with self.subTest(target=target):
                shared = source.split("private abbrev sharedDerivation", 1)[1]
                self.assertNotIn("(hcal :", shared)
                self.assertIn("have hcal := SurfaceDescendant.reconstructedCalibrationMatrix_eq", shared)
                self.assertIn("(V := W) (St := T) (RT := K)", shared)
                self.assertIn("(hline := hline)", shared)
                self.assertEqual("(hEzero := hEzero)" in shared, target != "X0")
                self.assertIn("simp only [packet_numeric_iff F P I G K B hcal", shared)
                self.assertIn("let law := packet_nonzero_of_wdvv F P I G K B Dq", shared)
                self.assertIn("simp only [submitted_value F P I G A L hA] at law", shared)
                self.assertIn("received m = IncomingCalibrationOperators.operator X m dir", shared)
                self.assertIn("PrimitiveCubicNativeTails.metric X eta * received m", shared)
                self.assertIn("PrimitiveCubicNativeTails.value_eq X directionIndex native_eta", shared)
                self.assertIn("simp only [native_value P I (A 2 (Fin 1))] at law", shared)
                for name in nonzero.PACKET_AUDITS:
                    self.assertEqual(source.count(f"#print axioms Packet.{name}\n"), 1)

    def test_compare_nonzero_rejects_equal_valued_other_exceptional_curve(self):
        source = self.sources["X2"]
        query = {**unmarked(source["request"]), "class": [0, 1, 0], "insertions": [["unit", 3]]}
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            (d / "request.json").write_text(json.dumps(query))
            held = cubic.serialized(source)
            (d / "calibration.json").write_bytes(held)
            (d / "packet.json").write_bytes(cubic.serialized(nov.packet("X2", 3, cubic.ENERGY["X2"], held)))
            for flags, message in (([], "requires --native-cubic"), (["--native-cubic"], "frozen nonzero")):
                run = subprocess.run([sys.executable, "-B", descendant.__file__, str(d / "request.json"),
                                      "--packet", str(d / "packet.json"), "--calibration", str(d / "calibration.json"),
                                      "--certificate", str(d / "proof.lean"), "--compare-nonzero", *flags],
                                     text=True, capture_output=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(message, run.stderr)
                self.assertFalse((d / "proof.lean").exists())

    def test_first_moment_requires_current_replay(self):
        frame = self.sources["X1"]["request"]
        query = {**unmarked(frame), "class": [1, 0], "insertions": [["pt", 1]]}
        selected = descendant.select(query, frame, require_full_order=False)
        with tempfile.TemporaryDirectory() as directory:
            stale = Path(directory) / "Replay.lean"
            stale.write_text("-- old archive\n")
            with patch.object(moment.replay, "OUTPUT", stale), self.assertRaisesRegex(ValueError, "archive"):
                moment.query_source("Packet", query, frame, selected)

    def test_cli_rejects_other_dimension_four_or_higher_requests(self):
        source = self.sources["X1"]
        held = cubic.serialized(source)
        with tempfile.TemporaryDirectory() as directory:
            request, packet, calibration, certificate = [
                Path(directory) / name for name in ("request.json", "packet.json", "held.json", "Query.lean")]
            packet.write_bytes(cubic.serialized(nov.packet("X1", 3, cubic.ENERGY["X1"], held)))
            calibration.write_bytes(held)
            query = {**unmarked(source["request"]), "class": [1, 0], "insertions": [["pt", 1]]}
            for change in ({"class": [0, 0]}, {"class": [0, 1]}, {"insertions": [["pt", 0]]},
                           {"class": [0, 0], "insertions": [["pt", 2]]},
                           {"insertions": [["pt", 1], ["unit", 0]]},
                           {"genus": 3}):
                with self.subTest(change=change):
                    request.write_text(json.dumps({**query, **change}))
                    result = subprocess.run([sys.executable, "-B", descendant.__file__, str(request),
                                             "--packet", str(packet), "--calibration", str(calibration),
                                             "--certificate", str(certificate), "--native-cubic"],
                                            capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    expected = "energy bound" if change.get("class") == [0, 1] else "cubic moment requires"
                    self.assertIn(expected, result.stderr)
                    self.assertFalse(certificate.exists())
                    self.assertFalse(result.stdout)

    def test_cli_rejects_coherent_alternatives(self):
        for target, mutation in (("X1", "diagonal"), ("X2", "provenance")):
            with self.subTest(mutation=mutation), tempfile.TemporaryDirectory() as directory:
                changed = deepcopy(self.sources[target])
                if mutation == "diagonal":
                    # The odd diagonal is invisible to the symplectic check.
                    # Match its row sum in T_4 so the flat unit still passes.
                    row = changed["rows"][1]
                    row["r_matrix"][3][0][0] = jet.encode(jet.RF.constant(1))
                    row["translation"][4][0] = jet.encode(jet.RF.from_json(row["translation"][4][0]) + 1)
                else:
                    changed["provenance"]["geometric_comparison"] = "proved"
                held = cubic.serialized(changed)
                energy = cubic.ENERGY[target]
                raw = cubic.serialized(nov.packet(target, 3, energy, held))
                nov.check(raw, target, 3, energy, held)
                request, packet, calibration, certificate = [
                    Path(directory) / name for name in ("request.json", "packet.json", "held.json", "Query.lean")]
                request.write_text(json.dumps(unmarked(changed["request"])))
                packet.write_bytes(raw)
                calibration.write_bytes(held)
                result = subprocess.run([sys.executable, "-B", descendant.__file__, str(request),
                                         "--packet", str(packet), "--calibration", str(calibration),
                                         "--certificate", str(certificate), "--native-cubic"],
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("cubic reconstruction", result.stderr)
                self.assertFalse(certificate.exists())
                self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()

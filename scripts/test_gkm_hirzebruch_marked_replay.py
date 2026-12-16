"""Offline binding and publication tests for the two-input marked 2E comparison."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import gkm_hirzebruch_marked_replay as bridge
import gkm_packet_descendant as packet


DATA = Path(__file__).resolve().parents[1] / "environments"
PINS = {"calibration_sha256": "c2766a9e157da07b29e2b71c0191b244ba591bd7cf1ff2750d07768efa5636a1",
        "archive_sha256": "27af1fd0bed2742fd5fbdb6a017b51101cecb7f871b9b29863be3f5fa302c634"}


def claims(audits):
    return [owner + "." + name for owner, names in audits for name in names]


class MarkedReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jet = (DATA / "gkm-hirzebruch-two-cubic.json").read_bytes()
        cls.loci = (DATA / "gkm-hirzebruch-two/marked.json").read_bytes()
        cls.request = json.loads(cls.jet)["request"]
        with patch("socket.socket.connect", side_effect=AssertionError("Network access")), \
                patch("subprocess.Popen", side_effect=AssertionError("External process")), \
                patch.object(bridge.marked, "prepare", wraps=bridge.marked.prepare) as bind:
            cls.stages, cls.receipt = bridge.prepare(cls.jet, cls.loci, **PINS)
        bind.assert_called_once_with(cls.loci, request=cls.request, archive_sha256=PINS["archive_sha256"])

    def test_shared_request_and_precision(self):
        info = self.receipt
        self.assertNotIn("kernel_checked", info)
        self.assertEqual([info[k] for k in ("target", "class", "genus", "markings")], ["X1", [2, 0], 2, 1])
        self.assertEqual((info["projection_codimension"], info["minimum_descendant_power"]), (3, 1))
        self.assertEqual(info["cubic_verified_basis_indices"], [0, 1, 2, 3])
        self.assertEqual(info["cubic_remaining_basis_indices"], [])
        self.assertEqual(info["cubic_scalar_checks_remaining"], 0)
        self.assertEqual(info["factor_coefficients"], {"vertices": 78, "legs": 48, "edges": 66})
        self.assertEqual(info["divisor_projector_disjointness"], "required")
        self.assertEqual((info["virtual_localization"], info["ordinary_base_change"]), ("required", "required"))
        jet, loci = info["calibration"], info["fixed_loci"]
        self.assertEqual(jet["calibration_sha256"], PINS["calibration_sha256"])
        self.assertEqual(loci["archive_sha256"], PINS["archive_sha256"])
        self.assertEqual(jet["classes"], [[0, 0], [1, 0], [0, 1], [2, 0]])
        self.assertEqual(jet["classes"], self.request["classes"])
        ref = info["lower_reference"]
        self.assertEqual(ref["classes"], [[0, 0], [1, 0]])
        self.assertEqual(ref["calibration_sha256"], "d2e8fd65c3a3d73361ecefc3e0d5edf64707343e93de001fbadfa2265657b30f")
        self.assertEqual(loci["frame_sha256"], self.request["source"]["state_bundle_sha256"])
        self.assertEqual(loci["basis"], self.request["surface_basis"])
        self.assertEqual((loci["class"], loci["powers"], loci["native_count"]), ([2, 0], [0], 30))

    def test_both_pins_cover_the_original_bytes(self):
        for jet, loci, error in ((self.jet + b" ", self.loci, "Wrong calibration digest"),
                                 (self.jet, self.loci + b" ", "Wrong marked archive digest")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                bridge.prepare(jet, loci, **PINS)

    def test_lower_reference_is_pinned(self):
        with patch.object(bridge, "PRIMITIVE_SHA256", "0" * 64), self.assertRaisesRegex(
                ValueError, "Wrong calibration digest"):
            bridge.prepare(self.jet, self.loci, **PINS)

    def test_rehash_cannot_replace_the_double_by_the_ruling(self):
        # Both classes have energy two. Their full coordinates are distinct.
        changed = json.loads(self.jet)
        changed["request"]["classes"][-2:] = [[2, 0], [0, 1]]
        jet = json.dumps(changed).encode()
        with self.assertRaisesRegex(ValueError, "different curve or projector frame"):
            bridge.prepare(jet, self.loci, calibration_sha256=sha256(jet).hexdigest(),
                           archive_sha256=PINS["archive_sha256"])
        changed = json.loads(self.loci)
        changed["class"] = [0, 1]
        loci = json.dumps(changed).encode()
        with self.assertRaisesRegex(ValueError, "marked schema"):
            bridge.prepare(self.jet, loci, calibration_sha256=PINS["calibration_sha256"],
                           archive_sha256=sha256(loci).hexdigest())

    def test_sources_bind_both_inputs_and_every_audit(self):
        self.assertEqual([m for m, _, _ in self.stages],
                         ["HirzebruchCubic", "HirzebruchMarked", "HirzebruchVertices", "HirzebruchLegs",
                          "HirzebruchEdges", "HirzebruchColumns", "HirzebruchPrimitive", "Comparison"])
        self.assertEqual(self.receipt["lean_sha256"],
                         {m: sha256(src.encode()).hexdigest() for m, src, _ in self.stages})
        required = {
            "HirzebruchCubic": {"certified", "frameCertified", "marked_scalar_entry",
                                 "marked_linear_entry", "marked_quadratic_entry"},
            "HirzebruchMarked": {"graph_constant", "marked_image", "insertions", "complete", "unique_support"},
            "HirzebruchVertices": {"v10100_2", "v32001_2", "v12110_2"},
            "HirzebruchLegs": {"l010_0", "l312_2", "l332_2"},
            "HirzebruchEdges": {"e0013_1", "e1131_2", "e0233_2"},
            "HirzebruchColumns": {"columns_0", "columns_2", "restricted_entries"},
            "HirzebruchPrimitive": {"native_norm", "native_forward", "native_loop"},
            "Comparison": {"restrictions", "fixed_sum", "degree_zero", "tested_class", "checked_of_wdvv",
                           "degree_one", "tested_linear", "linear_checked_of_wdvv",
                           "quadratic_difference", "cubic_difference",
                           "degree_two", "tested_quadratic", "quadratic_checked_of_wdvv",
                           "fixed_cubic", "packet_cubic", "ray_support", "restrict_cubic", "line_point_entries",
                           "line_point_through_three", "line_point_checked_of_wdvv",
                           "cubic_entries", "through_three", "tested_cubic", "cubic_checked_of_wdvv",
                           "lower_rows", "submitted_through_three", "submitted_class", "submitted_checked_of_wdvv"},
        }
        for module, source, audits in self.stages:
            with self.subTest(module=module):
                expected = claims(audits)
                self.assertLessEqual(required[module], {name for _, names in audits for name in names})
                self.assertEqual(len(expected), len(set(expected)))
                self.assertCountEqual(re.findall(r"^#print axioms (.+)$", source, re.M), expected)
        jet, marked, *products, cols, prim, (_, comparison, [(owner, names)]) = self.stages
        _, columns, [(column_ns, _)] = cols
        _, _, [(prim_ns, _)] = prim
        self.assertEqual(prim_ns, self.receipt["lower_reference"]["namespace"])
        self.assertIn("import HirzebruchPrimitive", comparison)
        for coeff in ("norm", "forward", "loop"):
            self.assertIn(f"← {prim_ns}.native_{coeff}", comparison)
        self.assertEqual(self.receipt["submitted_localization_degrees"], [0, 1, 2, 3])
        self.assertIn("(hvl : ∀ n ≤ 3, HirzebruchTwoMarkedDegree.part n", comparison)
        for decl in ("virtual_through_three", "assembled_eq", "checked_of_wdvv"):
            self.assertIn(f"HirzebruchTwoMarkedSubmitted.{decl}", comparison)
        self.assertIn("frameCertified certified lower_rows marked_scalar_entry hd", comparison)
        pair = (PINS["calibration_sha256"] + PINS["archive_sha256"]).encode()
        self.assertEqual(owner, "AxiomaticGW.GKM.ImportedHirzebruchComparison_" + sha256(pair).hexdigest()[:16])
        for module, _, [(ns, _)] in (jet, marked):
            self.assertIn("import " + module + "\n", comparison)
            self.assertIn("open " + ns + " (", comparison)
        self.assertIn("import HirzebruchColumns", comparison)
        self.assertIn("complete ray_support " + column_ns + ".restricted_entries j d", comparison)
        self.assertEqual(columns.count("private theorem column_"), 98)
        for j in (0, 2):
            for d in range(49):
                self.assertIn(f"restrictedEntry P norm inverseNorm R T {j} {d} =", columns)
                self.assertIn(f"weights (Pi.single {j} 1) {d} := by", columns)
                self.assertIn(f"exact column_{j}_{d}\n", columns)
        for module, src, audits in products:
            self.assertIn("import " + module, columns)
            for _, terms in audits:
                for term in terms:
                    self.assertIn(term, columns)
            self.assertIn("import HirzebruchCubic", src)
            self.assertIn("open " + jet[2][0][0] + " (X D Series norm inverseNorm P R T)", src)
            self.assertEqual(len(claims(audits)), self.receipt["factor_coefficients"][module.removeprefix("Hirzebruch").lower()])
            self.assertEqual(src.count("  factor_arithmetic\n"), len(claims(audits)))
            self.assertNotIn("HirzebruchTwoMarkedCubicWeights.weights", src)
        for name in names:
            self.assertEqual(self.receipt[name], owner + "." + name)
        self.assertIn("rows_eq G amp ins graph_constant restrictions a", comparison)
        self.assertIn("frameCertified.flatTensor certified β HirzebruchTwoWindow.double_mem 2 Z", comparison)
        self.assertIn("pr₀ (native a) = pr₀ (packet (fun _ ↦ a))", comparison)
        self.assertIn("(hr : 4 ≤ r)", comparison)
        self.assertIn("pr₁ (native a) = pr₁ (tensor (fun _ ↦ a))", comparison)
        self.assertIn("(hr : 3 ≤ r)", comparison)
        self.assertIn("pr₂ (native a) = pr₂ (tensor (fun _ ↦ a))", comparison)
        self.assertIn("HirzebruchTwoMarkedQuadratic.quadratic G frameCertified certified hd marked_quadratic_entry",
                      comparison)
        self.assertIn("(hr : 2 ≤ r)", comparison)
        self.assertIn("marked_scalar_entry hd marked_linear_entry marked_quadratic_entry L hA", comparison)
        jet_ns = jet[2][0][0]
        self.assertIn("HirzebruchTwoMarkedDegree.part 3 (native a)", comparison)
        self.assertIn("HirzebruchTwoMarkedDegree.part 3 (tensor (fun _ ↦ Pi.single j 1))", comparison)
        self.assertIn("HirzebruchTwoMarkedCubicWeights.weights a d", comparison)
        self.assertIn(f"HirzebruchTwoMarkedJetCubic.entry {jet_ns}.P {jet_ns}.norm {jet_ns}.inverseNorm",
                      comparison)
        self.assertIn(f"{jet_ns}.R {jet_ns}.T j d", comparison)
        self.assertEqual(comparison.count("StrataModule.basis (GenusTwoClassicalCubicRows.columns d)"), 2)
        self.assertIn(f"Supported {jet_ns}.P {jet_ns}.norm {jet_ns}.inverseNorm {jet_ns}.R {jet_ns}.T",
                      comparison)
        self.assertIn("line_point_entries (j : Fin 4) (hj : j = 1 ∨ j = 3) (d : Fin 49)", comparison)
        self.assertIn("entry_restrict ray_support j d", comparison)
        self.assertIn("entry_zero ray_support j hj", comparison)
        self.assertIn("HirzebruchTwoMarkedCubic.through_three_basis", comparison)
        self.assertIn("L hA j (line_point_entries j hj) n hn", comparison)
        self.assertIn("HirzebruchTwoMarkedCubic.checked_of_wdvv", comparison)
        self.assertIn("HirzebruchTwoMarkedCubic.through_three G D", comparison)
        self.assertIn("marked_quadratic_entry cubic_entries L hA a n hn", comparison)
        self.assertIn("marked_quadratic_entry cubic_entries L hA a r hr", comparison)
        self.assertIn("L hA j (cubic_entries j)", comparison)
        self.assertIn("(hr : 0 < r)", comparison)
        for degree in ("quadratic", "cubic"):
            self.assertIn(f"HirzebruchTwoMarkedHigher.{degree} amp ins G hd L hA frameCertified certified",
                          comparison)
        self.assertIn("marked_scalar_entry hd marked_linear_entry L hA", comparison)
        self.assertIn("restrictions frameCertified certified marked_scalar_entry", comparison)

    def test_stages_share_private_objects_and_publish_exact_sources(self):
        # Exercise the publication protocol only. Lean runs in the separate CLI replay.
        with tempfile.TemporaryDirectory() as tmp, patch.object(bridge, "verify_stage") as verify:
            output = Path(tmp) / "out"
            receipt = bridge.replay(self.jet, self.loci, output, **PINS)
            self.assertEqual(verify.call_count, len(self.stages))
            work = verify.call_args_list[0].args[0]
            self.assertFalse(work.exists())
            self.assertNotEqual(work, output)
            for call, (module, src, audits) in zip(verify.call_args_list, self.stages):
                self.assertEqual(call.args, (work, module, src, audits))
                self.assertEqual(call.kwargs, {"save_object": module != "Comparison"})
                self.assertEqual((output / (module + ".lean")).read_bytes(), src.encode())
            self.assertEqual({p.name for p in output.iterdir()}, {m + ".lean" for m, _, _ in self.stages})
            expected = [name for _, _, audits in self.stages for name in claims(audits)]
            self.assertEqual(receipt, dict(self.receipt, kernel_checked=expected))

    def test_invalid_audit_never_publishes_partial_results(self):
        # Exercise the real verify_stage and axiom parser with synthetic process output.
        joint = len(self.stages) - 1
        for index, claim, error in ((1, self.receipt["fixed_loci"]["graph_constant"], "Missing axiom audit"),
                                    (2, claims(self.stages[2][2])[0], "Unexpected axiom"),
                                    (3, claims(self.stages[3][2])[0], "Unexpected axiom"),
                                    (4, claims(self.stages[4][2])[0], "Unexpected axiom"),
                                    (5, claims(self.stages[5][2])[-1], "Unexpected axiom"),
                                    (6, claims(self.stages[6][2])[-1], "Unexpected axiom"),
                                    (joint, self.receipt["submitted_checked_of_wdvv"], "Unexpected axiom"),
                                    (joint, self.receipt["cubic_checked_of_wdvv"], "Unexpected axiom"),
                                    (joint, self.receipt["linear_checked_of_wdvv"], "Unexpected axiom"),
                                    (joint, self.receipt["quadratic_checked_of_wdvv"], "Unexpected axiom"),
                                    (joint, self.receipt["packet_cubic"], "Unexpected axiom"),
                                    (joint, self.receipt["line_point_checked_of_wdvv"], "Unexpected axiom")):
            runs = []
            for _, _, audits in self.stages[:index + 1]:
                log = "".join(f"'{name}' depends on axioms: [propext]\n"
                              for name in claims(audits) if name != claim)
                if index != 1 and claim in claims(audits):
                    log += f"'{claim}' depends on axioms: [UntrustedInput]\n"
                runs.append(subprocess.CompletedProcess([], 0, stdout=log))
            with self.subTest(claim=claim), tempfile.TemporaryDirectory() as tmp, \
                    patch.object(packet, "replay_lean", side_effect=runs) as lean:
                output = Path(tmp) / "out"
                with self.assertRaisesRegex(ValueError, error) as failure:
                    bridge.replay(self.jet, self.loci, output, **PINS)
                self.assertIn(claim, str(failure.exception))
                self.assertEqual(lean.call_count, index + 1)
                self.assertFalse(output.exists())
                self.assertFalse(lean.call_args.args[0].parent.exists())

    def test_existing_directory_is_preserved(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bridge, "verify_stage") as verify:
            prior = Path(tmp) / "Comparison.lean"
            prior.write_text("existing proof")
            with self.assertRaisesRegex(ValueError, "new output directory"):
                bridge.replay(self.jet, self.loci, Path(tmp), **PINS)
            verify.assert_not_called()
            self.assertEqual(prior.read_text(), "existing proof")


if __name__ == "__main__":
    unittest.main()

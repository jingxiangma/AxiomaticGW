"""Kernel binding of the submitted blowup jet to the pinned first-positive localization model."""
from pathlib import Path
import re
import tempfile

import check_gkm_inputs as codec
from export_gkm_certificate import polynomial_text, rational_text
import gkm_blowup_primitive_queries as queries
import gkm_novikov_action as exchange
from gkm_packet_descendant import verify_stage
from gkm_plane_primitive_calibration import quotient

jet = exchange.jet
COEFFICIENT_AUDITS = ("native_norm", "native_inverseNorm", "native_forward", "native_backward",
                      "native_loop", "native_translation", "native_eta", "native_unit", "native_diagonal")
AUDITED = (*COEFFICIENT_AUDITS, *queries.AUDITED)
IMPORTS = ("import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket\n"
           "import AxiomaticGW.GKM.GiventalNovikovFramePrecision\n" + queries.IMPORTS)


def factor_proofs(header, report, held):
    """Factor the scalar denominators appearing in the exchange's literal tables."""
    polynomials = {}

    def collect(value):
        if isinstance(value, list):
            for entry in value:
                collect(entry)
        if isinstance(value, dict):
            if {"numerator", "denominator"} <= value.keys():
                for key in ("numerator", "denominator"):
                    poly = value[key]
                    polynomials[polynomial_text(poly)] = codec.polynomial(poly)
            else:
                for entry in value.values():
                    collect(entry)

    state, _ = jet.frame_request(report["request"]["target"])
    collect([report, held, state["metric"]])
    proofs, lemmas = [], []
    for ident, expression in re.findall(r"^private def (factor\d+) : Coefficient := (.+(?:\n    \+ .+)*)$", header, re.M):
        poly = polynomials[expression]
        pieces = []
        for divisor, label in (({(1, 0): 1}, "x"), ({(0, 1): 1}, "y"),
                               ({(1, 0): 1, (0, 1): -1}, "(x-y)")):
            power = 0
            while (q := quotient(poly, divisor)) is not None:
                poly = q
                power += 1
            if power:
                pieces.append(label if power == 1 else f"{label}^{power}")
        if set(poly) != {(0, 0)}:
            # Arbitrary equivalent input fractions remain eligible for polynomial arithmetic.
            lemmas.append(ident)
            continue
        scale = poly[(0, 0)]
        if scale != 1 or not pieces:
            pieces.insert(0, "(" + rational_text(scale) + ")")
        lemma = ident + "_characters"
        proofs.append(f"private theorem {lemma} : {ident} = " + " * ".join(pieces)
                      + f" := by unfold {ident}; ring")
        lemmas.append(lemma)
    return proofs, lemmas


def quadratic_binding(curves, energy, idx, split, suffix=""):
    """Compare the mixed primitive coefficient and the cubic translation via the lower tables."""
    w = "PrimitiveNovikovWindow."
    series = f"D ({w}seriesLoop X) ({w}quadraticSeries X)"
    lines = [f"private theorem member{u} : b{u} ∈ D.bounded {energy} := by rw [bounded_frame]; decide +kernel"
             for u in range(len(curves))]
    lines += [f"theorem native_loop_two (i j : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    R 2 i j b = {w}quadraticSeries X i j b := by", split,
              f"  · rw [show {w}quadraticSeries X i j b0 = _ from {w}quadratic_zero X i j]",
              "    simp only [R, select, which0]",
              "    fin_cases i <;> fin_cases j <;> native_arith"]
    for u in range(1, len(curves)):
        lines += [f"  · have h := {w}quadratic_from_linear X ({curves[u].index(1)} : Fin {len(curves)-1}) i j",
                  f"    rw [← curve{u}, ← native_loop_one i j b{u} member{u}] at h",
                  f"    rw [h]; simp only [R, select, which{u}]",
                  "    fin_cases i <;> fin_cases j <;> native_arith"]
    lines += [f"theorem native_loop{suffix} (k : ℕ) (hk : k ≤ 2) (i j : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    R k i j b = GiventalNovikovJet.quadraticLoop {series} k i j b := by",
              "  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl",
              "  · exact native_loop_low 0 (by decide) i j b hb",
              "  · exact native_loop_one i j b hb",
              "  · exact native_loop_two i j b hb",
              f"theorem native_translation{suffix} (k : ℕ) (hk : k ≤ 3) (i : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    T k i b = GiventalNovikovJet.quadraticTranslation {series} k i b := by",
              "  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl"]
    for k in range(3):
        lines += [f"  · exact native_translation_low {k} (by decide) i b hb"]
    lines += [f"  rw [{w}translation_three X]", split]
    for u in range(len(curves)):
        simps = [f"splits{u}", f"← native_loop_two i _ b{u} member{u}"]
        for v in sorted({0, u}):
            simps += [f"← native_loop_one i _ b{v} member{v}",
                      f"← native_translation_low 2 (by decide) _ b{v} member{v}"]
        lines += ["  · simp only [" + ", ".join(simps) + "]",
                  f"    simp only [T, R, select, which0, which{u}]",
                  "    fin_cases i <;> native_arith"]
    return lines


def binding_declarations(report, held, header, *, cubic=None):
    req = report["request"]
    target = req["target"]
    order, energy = req["order"], req["energy_bound"]
    codec.require(order in (1, 2) or (order == 3 and cubic is not None), "Unsupported primitive jet order")
    low = "_low" if order >= 2 else ""
    certified = {1: "certified", 2: "certified_two", 3: "certified_three"}[order]
    name = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[target]
    family = "PlaneQuantumPairs" if target == "X0" else "BlowupQuantumIdempotents." + name
    frame = "SurfaceFrames." + name + ".request"
    curves = req["classes"]
    size = req["state_rank"]
    idx = f"Fin {size}"
    proofs, lemmas = factor_proofs(header, report, held)
    lines = ["open PrimitiveBlowupPacket", *proofs]
    w = "PrimitiveNovikovWindow."
    for u, curve in enumerate(curves[1:], 1):
        direction = curve.index(1)
        lines += [f"private theorem curve{u} : b{u} = {w}curve X ({direction} : Fin {len(curves)-1}) := by decide +kernel"]
    simps = [*lemmas, "X", "normTable", "inverseNormTable", "forwardTable", "backwardTable",
             "flatMetric", "matrixTable", "vectorTable", "b0", "GiventalNovikovJet.linearLoop",
             "GiventalNovikovJet.linearTranslation", "PrimitiveNovikovWindow.direction",
             "PrimitiveElliptic.moving", "FirstOrderFixedPoints.norm", "FirstOrderFixedPoints.inverseNorm",
             "FirstOrderFixedPoints.changeOfBasis", "FirstOrderFixedPoints.Pair.diff", "Pi.single_apply",
             "SemisimpleCalibration.presentation", "SemisimpleCalibration.gap", "EquivariantCalibrationReplay.energy",
             "EquivariantCalibrationReplay.request", "EquivariantCalibrationData." + name + ".energy",
             frame, family + ".presentation", family + ".weights", family + ".pairs",
             "EllipticClassicalDiagonal.diagonal", "Matrix.mul_apply", "Matrix.col",
             "Matrix.one_apply", "Matrix.diagonal_apply", "Fin.sum_univ_succ", "Fin.sum_univ_three",
             "Matrix.cons_val_two", "Matrix.cons_val_three", "Matrix.cons_val_four"]
    nonzero = "x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero"
    if order == 3:
        # Normalize a signed character before ring_nf expands its inverse cube.
        simps += ["EllipticClassicalDiagonal.tangent", "CurveConventionCertificate.character",
                  f"CurveFrames.{name}.request", "← sub_eq_add_neg"]
    initial_nonzero = nonzero
    if order >= 2:
        # ring_nf may order the gap as a sum with a leading minus sign.
        for a, b in (("x", "y"), ("y", "x")):
            label = f"neg_{a}_add_{b}_ne"
            lines += [f"private theorem {label} : -{a} + {b} ≠ 0 := by",
                      f"  rw [add_comm, ← sub_eq_add_neg]; exact {b}_sub_{a}_ne_zero"]
            nonzero += ", " + label
    if order == 3:
        initial_nonzero = nonzero
    lines += ['local macro "native_arith" : tactic => `(tactic|',
              "  (simp +decide [" + ", ".join(simps) + "] <;>",
              f"   field_simp [{initial_nonzero}] <;> ring_nf <;>",
              f"   field_simp [{nonzero}] <;> ring))"]
    split = "  rw [bounded_frame] at hb\n  simp only [Finset.mem_insert, Finset.mem_singleton] at hb\n  rcases hb with " + " | ".join(["rfl"]*len(curves))
    dual_split = "fin_cases i <;> fin_cases j <;> native_arith"
    lines += [f"private theorem classical_forward : forwardTable 0 = (EquivariantCalibrationReplay.request X).restrictions := by",
              f"  funext i j; simpa only [P, select, which0, X, EquivariantCalibrationReplay.request] using constant_restrictions i j",
              "private theorem classical_backward : backwardTable 0 = (EquivariantCalibrationReplay.tables X).inverse := by",
              "  have h : backwardTable 0 * forwardTable 0 = 1 := by", "    ext i j; " + dual_split,
              "  have hP := (EquivariantCalibrationReplay.accepted X).restrictions_inverse",
              "  rw [(EquivariantCalibrationReplay.accepted X).restrictions_eq, ← classical_forward] at hP",
              "  calc backwardTable 0 = backwardTable 0 * 1 := (mul_one _).symm",
              "       _ = backwardTable 0 * (forwardTable 0 * _) := by rw [hP]",
              "       _ = _ := by rw [← mul_assoc, h, one_mul]"]
    specs = (("norm", "norm", "seriesNorm", False, None, None),
             ("inverseNorm", "inverseNorm", "seriesInverseNorm", False, None, None),
             ("forward", "P", "forwardSeries", True, "forward_fst", "forward_snd"),
             ("backward", "Q", "backwardSeries", True, "backward_fst", "backward_snd"),
             ("loop_one", "R 1", "seriesLoop", True, "PrimitiveElliptic.linear_constant", "loop_snd"))
    for label, function, series, matrix, at_zero, at_positive in specs:
        ijs = "i j" if matrix else "i"
        lines += [f"{'private ' if label == 'loop_one' else ''}theorem native_{label} ({ijs} : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
                  f"    {function} {ijs} b = {w}{series} X {ijs} b := by", split]
        for u in range(len(curves)):
            lines += [f"  · simp only [{function.split()[0]}, select, which{u}]"]
            where = f"curve{u}, representative_curve" if u else f"b0, {w}representative_zero"
            simpl = at_positive if u else at_zero
            lines += [f"    rw [{w}{series}, {where}" + (", " + simpl if simpl else "") + "]"]
            if label in ("norm", "inverseNorm") and not u:
                field = "1" if label == "norm" else "2"
                lines += [f"    change _ = " + (f"({frame}.euler i)⁻¹" if label == "norm" else f"{frame}.euler i"),
                          f"    simpa only [{function}, select, which0, state_frame] using (constant_metric i).{field}"]
            elif label in ("forward", "backward") and not u:
                lines += [f"    exact congrFun (congrFun classical_{label} i) j"]
            else:
                if label == "backward":
                    lines += ["    rw [← classical_backward]"]
                lines += ["    " + (dual_split if matrix else "fin_cases i <;> native_arith")]
    # Compare all Taylor degrees, including the normalized constant R and zero low-order T.
    lines += [f"theorem native_loop{low} (k : ℕ) (hk : k ≤ 1) (i j : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    R k i j b = GiventalNovikovJet.linearLoop D ({w}seriesLoop X) k i j b := by",
              "  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl",
              f"  · rw [({w}certified X).normalized b hb i j]",
              "    " + split.strip().replace("\n  ", "\n    ")]
    for u in range(len(curves)):
        selected = f"which{u}, nz{u}" if u else "b0"
        lines += [f"    · simp only [R, select, {selected}]",
                  "      fin_cases i <;> fin_cases j <;> rfl"]
    lines += ["  · exact native_loop_one i j b hb",
              f"theorem native_translation{low} (k : ℕ) (hk : k ≤ 2) (i : {idx}) (b : X.Curve) (hb : b ∈ D.bounded {energy}) :",
              f"    T k i b = GiventalNovikovJet.linearTranslation D ({w}seriesLoop X) k i b := by",
              "  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl"]
    for _ in range(2):
        lines += ["  · " + split.strip().replace("\n", "\n  ") + " <;> fin_cases i <;> rfl"]
    lines += ["  · rw [translation_two]", "    simp_rw [← native_loop_one i _ b hb]",
              "    " + split.strip().replace("\n  ", "\n    ")]
    for u in range(len(curves)):
        lines += [f"    · simp only [T, R, select, which{u}]", "      fin_cases i <;> native_arith"]
    if order >= 2:
        lines += quadratic_binding(curves, energy, idx, split, "_quadratic" if order == 3 else "")
    if order == 3:
        lines += cubic(curves, energy, idx, split)
    lines += [f"theorem native_eta (i j : {idx}) (b : X.Curve) (_hb : b ∈ D.bounded {energy}) :",
              f"    eta i j b = {w}surfaceMetric X i j b := by",
              "  by_cases hb : b = 0", "  · subst b",
              f"    rw [{w}surfaceMetric, NovikovSeries.coeff_C_zero, ← metric_classical]",
              "    change flatMetric i j = _", "    " + dual_split,
              "  · rw [eta, if_neg hb]; exact (NovikovSeries.coeff_C_ne D hb _).symm",
              f"theorem native_unit (i : {idx}) (b : X.Curve) (_hb : b ∈ D.bounded {energy}) :",
              f"    unit i b = {w}surfaceUnit X i b := by",
              "  by_cases hb : b = 0", "  · subst b",
              f"    rw [{w}surfaceUnit, NovikovSeries.coeff_C_zero]; fin_cases i <;> rfl",
              "  · simp only [unit, hb, false_and, if_false]; exact (NovikovSeries.coeff_C_ne D hb _).symm",
              f"theorem certified : GiventalNovikovJet.Certified D {energy} {order} norm inverseNorm R T :=",
              f"  ({w}{certified} X).of_agree native_norm native_inverseNorm native_loop native_translation",
              f"theorem frameCertified : GiventalNovikovFrame.Certified D {energy} norm P Q eta unit :=",
              f"  ({w}frame X).of_agree native_norm native_forward native_backward native_eta native_unit",
              f"theorem native_diagonal : type_of% ({w}native_diagonal X) := {w}native_diagonal X"]
    return "\n".join(lines)


def certificate_source(packet, held_bytes):
    req = packet["request"]
    codec.require(req["target"] in ("X1", "X2") and req["order"] == req["energy_bound"] == 1,
                  "Expected a blowup packet at its first positive energy and loop order one")
    held = jet.decode(held_bytes)
    marker = "-- BEGIN NATIVE COEFFICIENT BINDING"
    source, ns = exchange.lean_source(packet, held_bytes, certification=marker)
    body = binding_declarations(packet, held, source)
    end = "\n".join(f"#print axioms {ns}.{name}" for name in AUDITED)
    return (IMPORTS + source.replace(marker, body)
            + f"\nnamespace {ns}\nnoncomputable section\n" + queries.class_comparison_source()
            + f"\n{end}\nend\nend {ns}\n", ns)


def replay(packet, held_bytes, output_path):
    source, ns = certificate_source(packet, held_bytes)
    with tempfile.TemporaryDirectory(prefix="gw-native-blowup-") as tmp:
        verify_stage(Path(tmp), "NativeBlowup", source, [(ns, exchange.audited_theorems(1) + AUDITED)])
    output_path.write_text(source)
    return {"target": packet["request"]["target"], "calibration_sha256": jet.sha(held_bytes),
            "provenance": jet.decode(held_bytes)["provenance"],
            "theorems": {name: ns + "." + name for name in AUDITED}}

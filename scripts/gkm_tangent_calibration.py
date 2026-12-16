#!/usr/bin/env python3
"""Compare the zero curve class of a finite Novikov packet with a native tangent jet."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

import gkm_novikov_action as nov
import gkm_semisimple_action as jet
from check_gkm_inputs import require
from gkm_packet_descendant import verify_stage


BINDINGS = ("tangent_matrix", "tangent_translation", "tangent_graphClass", "tangent_surfaceGraphClass")
GENUS_TWO_HODGE = "tangent_genusTwoHodge"


def bindings(order):
    """The unmarked genus-two comparison needs all three loop orders."""
    return BINDINGS + ((GENUS_TWO_HODGE,) if order >= 3 else ())


def combined_audits(order, native_ns, finite_ns, *extra):
    """Check the same native and finite declarations in both tangent replay paths."""
    native = ("state_frame", "certified", "formal_laws", "classExpression",
              "classExpression_independent", "source_binding", *jet.HODGE_DECLARATIONS)
    return [(native_ns, native), (finite_ns, (*nov.audited_theorems(order), *bindings(order), *extra))]


def calibration(native_bytes, target, order):
    """Check the independently pinned native jet and preserve its actual R and T tables."""
    native = jet.check(native_bytes, target, order)
    frame, _ = jet.frame_request(target)
    request = nov.request(target, order, 0)
    row = {"class": request["classes"][0],
           "metric": [jet.encode(jet.RF.constant(1) / jet.RF.from_json(e)) for e in native["euler"]],
           "inverse_metric": native["euler"],
           "surface_to_projector": frame["basis_to_fixedpoint"],
           "projector_to_surface": frame["fixedpoint_to_basis"],
           "r_matrix": native["r_matrix"], "translation": native["translation"]}
    return {"request": request, "provenance": {
        "kind": "classical_tangent_bernoulli",
        "native_jet_schema_version": native["schema_version"],
        "native_jet_kind": native["kind"], "native_jet_sha256": jet.sha(native_bytes),
        "producer": native["source"],
    }, "rows": [row]}


def check(calibration_bytes, native_bytes, target, order, energy=0):
    expected = calibration(native_bytes, target, order)
    held = jet.decode(calibration_bytes)
    if energy == 0:
        require(nov.same(held, expected),
                "Calibration differs from the supplied native tangent jet or its class-zero frame")
        return expected
    frame = nov.request(target, order, energy)
    require(nov.same(held["request"], frame), "Quantum calibration has a different requested frame")
    zero = tuple(expected["request"]["classes"][0])
    quantum = nov.read_rows(held["rows"], frame)
    native = nov.read_rows(expected["rows"], expected["request"])
    require(quantum[zero] == native[zero],
            "Zero curve row differs from the native tangent jet or its classical frame")
    return held


def graph_binding_source(order, rank, native_ns, frame, energy):
    """Use both loop tables and the held fixed-point frame to compare entire graph sums."""
    return f"""
open EquivariantCoefficients
variable {{C : StableCurveCohomology Coefficient}} {{S : Type}} [Fintype S]

private theorem tangent_classical_class (g : ℕ) (s : StableArity g S)
    (d : StableArity.dimension g S ≤ {order}) (Z : StrataRealization C g S)
    (a : S → Fin {rank} → Coefficient) :
    GiventalGraphAction.graphClass (certified.classical D) g Z a =
      {native_ns}.classExpression g s d Z a := by
  let R₀ : ℕ → Matrix (Fin {rank}) (Fin {rank}) Coefficient := fun k i j ↦ R k i j 0
  let T₀ : ℕ → Fin {rank} → Coefficient := fun k i ↦ T k i 0
  have compare (e : Fin {rank} → Coefficient) (he : e = {native_ns}.euler)
      (J : GiventalJet.Certified {order} e R₀ T₀) :
      GiventalGraphAction.graphClass J g Z a = {native_ns}.classExpression g s d Z a := by
    subst e
    apply GiventalGraphAction.graphClass_independent J {native_ns}.certified s d d
    · intro k hk
      funext i j
      let k' : Fin {order + 1} := ⟨k, by omega⟩
      exact (tangent_matrix k' i j).trans
        (congrFun (congrFun ({native_ns}.classical_matrix k') i) j).symm
    · intro k hk
      funext i
      let k' : Fin {order + 2} := ⟨k, by omega⟩
      exact (tangent_translation k' i).trans
        (congrFun ({native_ns}.classical_translation k') i).symm
  exact compare _ (funext (fun i ↦ (constant_metric i).2.trans
    (congrFun (state_frame.trans {native_ns}.state_frame.symm) i))) (certified.classical D)

/-- The whole zero-curve graph sum equals the native field action for ordered projector insertions. -/
theorem tangent_graphClass (hb : 0 ∈ D.bounded {energy}) (g : ℕ) (s : StableArity g S)
    (d : StableArity.dimension g S ≤ {order}) (Z : StrataRealization C g S)
    (a : S → Fin {rank} → Series) :
    classExpression 0 hb g s d Z a = {native_ns}.classExpression g s d Z (fun m i ↦ a m i 0) :=
  (GiventalNovikovClassical.graphClass_zero certified hb g Z a).trans
    (tangent_classical_class g s d Z _)

/-- For surface insertions the same identity uses the original toric restriction matrix. -/
theorem tangent_surfaceGraphClass (hb : 0 ∈ D.bounded {energy}) (g : ℕ) (s : StableArity g S)
    (d : StableArity.dimension g S ≤ {order}) (Z : StrataRealization C g S)
    (a : S → Fin {rank} → Series) :
    surfaceClassExpression 0 hb g s d Z a = {native_ns}.classExpression g s d Z
      (fun m ↦ SurfaceFrames.{frame}.request.restrictions.mulVec (fun i ↦ a m i 0)) := by
  have frame : P.map (GiventalNovikovClassical.augmentation D) =
      SurfaceFrames.{frame}.request.restrictions := funext (fun i ↦ funext (constant_restrictions i))
  unfold surfaceClassExpression
  rw [GiventalNovikovClassical.surfaceClass_zero frameCertified certified, frame]
  exact tangent_classical_class g s d Z _
"""


def genus_two_binding(rank, native_ns):
    """At stable dimension three, compare the submitted tensor with the native Hodge theory."""
    return f"""
/-- At zero curve class, the entire unmarked genus-two tensor agrees with
the Hodge theory formed from the submitted signed tangent characters. -/
theorem {GENUS_TWO_HODGE}
    {{Z : ∀ g V, [Fintype V] → StrataRealization C g V}}
    {{G : GiventalSmallSplits.Geometry Z}} (B : UnmarkedGenusTwo.Geometry G)
    (a : Fin 0 → Fin {rank} → Coefficient) :
    frameCertified.flatTensor certified 0
      ((D.mem_bounded _ _).mpr (by simp only [map_zero, Nat.zero_le])) 2 (Z 2 (Fin 0)) a =
      ({native_ns}.inSurfaceBasis B.geometry.chern).omega 2 _
        (GiventalGenusTwoHandle.stable (Fin 0)) a := by
  let st := GiventalGenusTwoHandle.stable (Fin 0)
  have hd : StableArity.dimension 2 (Fin 0) = 3 := by decide
  rw [frameCertified.flatTensor_apply, {native_ns}.inSurfaceBasis,
    CohFT.comap_omega_apply, {native_ns}.class_theory_eq]
  refine (tangent_surfaceGraphClass _ 2 st (by decide) (Z 2 (Fin 0))
    (fun m i ↦ NovikovSeries.C D (a m i))).trans ?_
  refine ({native_ns}.classExpression_independent ({native_ns}.canonicalJet 3)
    st (by decide) hd.le ?_ ?_ _ _).trans ?_
  · intro k hk
    exact {native_ns}.classical_matrix ⟨k, by omega⟩
  · intro k hk
    exact {native_ns}.classical_translation ⟨k, by omega⟩
  have compare (e : Fin {rank} → Coefficient) (he : e = (EquivariantCalibrationReplay.request X).euler)
      (J : GiventalJet.Certified 3 e {native_ns}.classicalR {native_ns}.classicalT)
      (v w : Fin 0 → Fin {rank} → Coefficient) :
      GiventalGraphAction.graphClass J 2 (Z 2 (Fin 0)) v =
        (SurfaceHodgeCohFT.theory X B.geometry.chern).omega 2 _ st w := by
    subst e
    rw [Subsingleton.elim v w]
    exact UnmarkedGenusTwo.comparison X w B
  exact compare _ {native_ns}.state_frame ({native_ns}.canonicalJet 3) _ _
"""


def finite_surface_binding(order, rank, frame, energy, native_ns, finite_ns):
    """Identify the retained graph class below or above the ambient dimension."""
    return f"""
namespace {finite_ns}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
noncomputable section
variable {{C : StableCurveCohomology Coefficient}} {{S : Type}} [Fintype S]

theorem tangent_surface_at_order (b : X.Curve) (hb : b ∈ D.bounded {energy}) (hz : b = 0) (g : ℕ)
    (Z : StrataRealization C g S) (a : S → Fin {rank} → Series) :
    frameCertified.surfaceClass certified b hb g Z a = GiventalGraphAction.graphClass
      {native_ns}.certified g Z (fun m ↦ SurfaceFrames.{frame}.request.restrictions.mulVec
        (fun i ↦ a m i 0)) := by
  subst b
  have frame : P.map (GiventalNovikovClassical.augmentation D) =
      SurfaceFrames.{frame}.request.restrictions := funext (fun i ↦ funext (constant_restrictions i))
  rw [GiventalNovikovClassical.surfaceClass_zero frameCertified certified, frame]
  let R₀ : ℕ → Matrix (Fin {rank}) (Fin {rank}) Coefficient := fun k i j ↦ R k i j 0
  let T₀ : ℕ → Fin {rank} → Coefficient := fun k i ↦ T k i 0
  have compare (e : Fin {rank} → Coefficient) (he : e = {native_ns}.euler)
      (J : GiventalJet.Certified {order} e R₀ T₀) (inputs : S → Fin {rank} → Coefficient) :
      GiventalGraphAction.graphClass J g Z inputs =
        GiventalGraphAction.graphClass {native_ns}.certified g Z inputs := by
    subst e
    apply GiventalGraphAction.graphClass_at_order
    · intro k hk
      funext i j
      let k' : Fin {order + 1} := ⟨k, by omega⟩
      exact (tangent_matrix k' i j).trans
        (congrFun (congrFun ({native_ns}.classical_matrix k') i) j).symm
    · intro k hk
      funext i
      let k' : Fin {order + 2} := ⟨k, by omega⟩
      exact (tangent_translation k' i).trans
        (congrFun ({native_ns}.classical_translation k') i).symm
  exact compare _ (funext (fun i ↦ (constant_metric i).2.trans
    (congrFun (state_frame.trans {native_ns}.state_frame.symm) i))) (certified.classical D) _
#print axioms {finite_ns}.tangent_surface_at_order
end
end {finite_ns}
"""


def fraction_agreements(held, native):
    """Prove equal entries written with different rational-function denominators."""
    matrices = ((a, b) for left, right in zip(held["r_matrix"], native["r_matrix"])
                for row, other in zip(left, right) for a, b in zip(row, other))
    vectors = ((a, b) for left, right in zip(held["translation"], native["translation"])
               for a, b in zip(left, right))
    pairs, names = {}, {}
    for table, entries in (("matrix", matrices), ("translation", vectors)):
        names[table] = []
        for a, b in entries:
            if nov.same(a, b):
                continue
            key = json.dumps([a, b], sort_keys=True)
            if key not in pairs:
                pairs[key] = (a, b, f"entry{len(pairs)}")
            name = pairs[key][2]
            if name not in names[table]:
                names[table].append(name)
    if not pairs:
        return [], names
    values = [value for a, b, _ in pairs.values() for value in (a, b)]
    code, scalar, denominators = jet.coefficient_source(values, [])
    source = ["namespace NativeFractions", "open EquivariantCoefficients", *code]
    for a, b, name in pairs.values():
        denominator_names = [denominators.get(json.dumps(v["denominator"], separators=(",", ":")))
                             for v in (a, b)]
        nonzero = [d + "_ne" if d else "one_ne_zero" for d in denominator_names]
        left, right = [jet.polynomial_text(v["numerator"]) for v in (a, b)]
        nl, nr = [denominators.get(json.dumps(v["numerator"], separators=(",", ":")), poly)
                  for v, poly in ((a, left), (b, right))]
        dl, dr = [d or "1" for d in denominator_names]
        source.extend([
            f"theorem {name} : ({scalar(a)} : Coefficient) = {scalar(b)} := by",
            f"  have h : (({nl}) : Coefficient) / {dl} = ({nr}) / {dr} := by",
            f"    apply (div_eq_div_iff {nonzero[0]} {nonzero[1]}).mpr",
            f"    change (({left}) : Coefficient) * ({jet.polynomial_text(b['denominator'])}) =",
            f"      ({right}) * ({jet.polynomial_text(a['denominator'])})",
            "    ring",
            "  simpa only [div_one] using h" if None in denominator_names else "  exact h", ""])
    return [*source, "end NativeFractions", ""], names


def table_agreement(indices, mismatches, order):
    split = "fin_cases k <;>" if order else "fin_cases k;"
    if not mismatches:
        return f"by {split} rfl"
    entries = " <;> ".join("fin_cases " + i for i in indices)
    proofs = " | ".join("exact NativeFractions." + name for name in mismatches)
    return f"by\n    {split} first | rfl | ({entries} <;> first | rfl | {proofs})"


def classical_certification(native_ns, frame, order, factors):
    """Transport the checked native jet and compare both frame tables at energy zero."""
    replay = f"SurfaceReplay.{frame}"
    tables = [f"{replay}.{name}" for name in ("tables", "values", "numerators", "denominators")]
    reduce = jet.simp_text(tables + ["Matrix.cons_val", "Matrix.of_apply"])
    simp = jet.simp_text(["backwardTable", "flatMetric", *factors.values(),
                          *jet.VECTOR_SIMP, *jet.MAP_SIMP])
    return f"""/-- Only the zero curve survives. Transport the native finite laws along
the submitted loop and translation tables, including the last shifted order. -/
theorem certified : GiventalNovikovJet.Certified D 0 {order} norm inverseNorm R T := by
  refine GiventalNovikovJet.Certified.of_classical D (euler := euler)
    (fun i ↦ (constant_metric i).1) (fun i ↦ (constant_metric i).2) ?_
  rw [state_frame, ← {native_ns}.state_frame]
  refine {native_ns}.certified.of_agree ?_ ?_
  · intro k hk
    funext i j
    interval_cases k{' <;>' if order else ';'} rfl
  · intro k hk
    funext i
    interval_cases k <;> rfl

/-- The submitted frame is the accepted classical one at its only retained curve. -/
theorem frameCertified : GiventalNovikovFrame.Certified D 0 norm P Q eta unit := by
  refine SurfaceClassicalFrame.certified X norm P Q eta unit constant_restrictions ?_ ?_ ?_ ?_
  · intro i j
    change backwardTable 0 i j = {replay}.tables.inverse i j
    fin_cases i <;> fin_cases j <;> dsimp only [{reduce}]
    all_goals norm_num only [{simp}]
  · intro i j
    change flatMetric i j = {replay}.tables.metric i j
    fin_cases i <;> fin_cases j <;> dsimp only [{reduce}]
    all_goals norm_num only [{simp}]
  · intro i
    change (if (0 : X.Curve) = 0 ∧ i = 0 then (1 : Coefficient) else 0) =
      if i = 0 then 1 else 0
    simp only [true_and]
  · intro i
    rw [← show euler = (EquivariantCalibrationReplay.request X).euler from state_frame]
    exact (constant_metric i).1"""


def combined_source(native, packet, held):
    """Bind the realized zero-curve coefficient of each v2 series to Bernoulli coefficients."""
    native_proof, native_ns = jet.lean_source(native)
    order, rank = packet["request"]["order"], packet["request"]["state_rank"]
    target = packet["request"]["target"]
    surface = nov.SURFACES[target]
    frame = next(name for label, name, _ in jet.FRAMES if label == target)
    # A different rational presentation still uses the general coefficientwise proof.
    held_rows = jet.decode(held)["rows"]
    lift = packet["request"]["energy_bound"] == 0 and nov.same(packet["rows"], held_rows)

    def certification(factors):
        return classical_certification(native_ns, frame, order, factors)

    finite_proof, finite_ns = nov.lean_source(packet, held, certification=certification if lift else None)
    agreements, entries = fraction_agreements(held_rows[0], native)
    theorem_source = [
        f"namespace {finite_ns}", "open AxiomaticGW AxiomaticGW.GKM", "noncomputable section",
        *agreements,
        "/-- Every retained zero-class matrix coefficient equals the signed toric Bernoulli series. -/",
        f"theorem tangent_matrix (k : Fin {order + 1}) (i j : Fin {rank}) :",
        f"    R k i j 0 = GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix {surface}) k i j := by",
        "  obtain ⟨_, _, _, _, _, hr, _⟩ := source_binding",
        "  change matrixTable k 0 i j = _", "  rw [hr k]",
        f"  have table : held_matrixTable k 0 i j = {native_ns}.R k i j := " +
        table_agreement(("i", "j"), entries["matrix"], order),
        f"  exact table.trans (congrFun (congrFun ({native_ns}.classical_matrix k) i) j)", "",
        "/-- The flat-unit translation agrees through the extra shifted order. -/",
        f"theorem tangent_translation (k : Fin {order + 2}) (i : Fin {rank}) :",
        f"    T k i 0 = GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation {surface}) k i := by",
        "  obtain ⟨_, _, _, _, _, _, ht⟩ := source_binding",
        "  change vectorTable k 0 i = _", "  rw [ht k]",
        f"  have table : held_vectorTable k 0 i = {native_ns}.T k i := " +
        table_agreement(("i",), entries["translation"], order + 1),
        f"  exact table.trans (congrFun ({native_ns}.classical_translation k) i)", "",
        graph_binding_source(order, rank, native_ns, frame, packet["request"]["energy_bound"]),
        *([genus_two_binding(rank, native_ns)] if order >= 3 else []),
        *(f"#print axioms {finite_ns}.{name}" for name in bindings(order)),
        "end", f"end {finite_ns}", ""]
    first, second = native_proof.splitlines(), finite_proof.splitlines()
    imports = dict.fromkeys(line for line in first + second if line.startswith("import "))
    if order >= 3:
        imports["import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoComparison"] = None
    if lift:
        imports.update(dict.fromkeys(("import AxiomaticGW.GKM.GiventalNovikovClassicalLift",
                                      "import AxiomaticGW.GKM.Fixtures.SurfaceClassicalFrame",
                                      "import Mathlib.Tactic.IntervalCases")))
    body = [line for line in first + second if not line.startswith("import ")]
    return "\n".join(["import AxiomaticGW.GKM.GiventalNovikovClassical", *imports, *body, *theorem_source]), native_ns, finite_ns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    export = sub.add_parser("export", help="write a v2 calibration source for energy zero")
    verify = sub.add_parser("check", help="check the native source of the zero curve row")
    replay = sub.add_parser("replay", help="certify the packet and identify its zero curve graph class")
    export.add_argument("native_jet", type=Path)
    verify.add_argument("calibration", type=Path)
    replay.add_argument("packet", type=Path)
    replay.add_argument("--calibration", required=True, type=Path)
    for command in (verify, replay):
        command.add_argument("--native-jet", required=True, type=Path)
        command.add_argument("--energy", type=int, default=0,
                             help="energy bound of the independently held Novikov calibration")
    for command in (export, replay):
        command.add_argument("--output", required=True, type=Path)
    for command in (export, verify, replay):
        command.add_argument("--target", choices=nov.GENERATORS, required=True)
        command.add_argument("--order", type=int, required=True)
    args = parser.parse_args()
    native_bytes = args.native_jet.read_bytes()
    if args.command == "export":
        result = calibration(native_bytes, args.target, args.order)
        args.output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
        return
    held = args.calibration.read_bytes()
    check(held, native_bytes, args.target, args.order, args.energy)
    if args.command == "check":
        print(json.dumps({"checked": "native_tangent_calibration", "target": args.target,
                          "order": args.order, "energy": args.energy, "native_jet_sha256": jet.sha(native_bytes)}))
        return
    packet_bytes = args.packet.read_bytes()
    packet = nov.check(packet_bytes, args.target, args.order, args.energy, held)
    source, native_ns, finite_ns = combined_source(jet.decode(native_bytes), packet, held)
    audits = combined_audits(args.order, native_ns, finite_ns)
    with tempfile.TemporaryDirectory(prefix="gw-tangent-novikov-") as tmp:
        verify_stage(Path(tmp), "TangentNovikov", source, audits)
    args.output.write_text(source)
    print(json.dumps({"target": args.target, "order": args.order, "energy": args.energy,
                      "packet_sha256": jet.sha(packet_bytes), "calibration_sha256": jet.sha(held),
                      "native_jet_sha256": jet.sha(native_bytes), "certified": finite_ns + ".certified",
                      **({key: finite_ns + "." + name for key, name in nov.GENUS_TWO_AUDITS.items()}
                         if args.order >= 3 else {}),
                      **{name: finite_ns + "." + name for name in bindings(args.order)}}))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)

"""Bind a complete one-marked elliptic localization sum to the native semisimple packet."""

from check_gkm_inputs import integer, require
from export_admcycles_certificate import rational_text
from gkm_small_quantum_generators import BASIS
from gkm_stable_locus_replay import fraction
from gkm_three_point_descendants import TARGETS


IMPORTS = ("import AxiomaticGW.GKM.EllipticCoverStabilization\n"
           "import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass\n"
           "import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint\n"
           "import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticReplay\n")


def ordinary_candidate(integral):
    """Propose the regular limit from a lowest-degree denominator term.

    This works even for unreduced presentations of a regular fraction.
    Lean independently proves both regularity and the exact candidate value.
    """
    f = fraction(integral)
    index = min(f.denominator, key=sum)
    return f.numerator.get(index, 0) / f.denominator[index]


def low_comparison(target, direction, column, power, scalar, constant, integral):
    """Check both coefficients independently against the finite native archive."""
    _, frame, surface = next(t for t in TARGETS if t[0] == target)
    state = f"((EquivariantCalibrationReplay.request .{surface}).restrictions.col {column})"
    archive = f"PrimitiveEllipticReplay.{frame}.Generator{direction}"
    x = "." + surface
    audits = ["primitive_request", "equivariant_inventory", "ordinary_native"]
    ordinary = rational_text(ordinary_candidate(integral))

    source = f"""
section
open PrimitiveNovikovWindow

/-- This archive entry has the submitted full curve, marked state and power. -/
theorem primitive_request : request = {archive}.requests {power} {column} := by decide +kernel

/-- Compare the complete rational function before ordinary specialization. -/
theorem equivariant_inventory : ({scalar(integral)} : Coefficient) =
    {archive}.equivariant {power} {column} := by
  norm_num [{archive}.equivariant, {archive}.numerators,
    {archive}.denominators, embed_C, embed_X_zero, embed_X_one]

/-- The exact native fraction has the same ordinary limit as the submitted query. -/
theorem ordinary_native : Specializes ({scalar(integral)} : Coefficient) ({ordinary}) ∧
    SurfaceGenusOne.queryValue? request = some ({ordinary}) := by
  have h : {archive}.ordinary {power} {column} = {ordinary} := by decide +kernel
  rw [equivariant_inventory, primitive_request, ← h]
  exact ⟨{archive}.specializes {power} {column}, {archive}.ordinary_replay {power} {column}⟩
"""
    if power == 0:
        presentation = "PlaneQuantumPairs" if target == "X0" else f"BlowupQuantumIdempotents.{frame}"
        source += f"""
local macro "simplify_moving_trace" : tactic => `(tactic|
  (norm_num [SemisimpleCalibration.presentation, EquivariantCalibrationReplay.request,
    {presentation}.presentation, {presentation}.pairs, {presentation}.weights,
    SurfaceFrames.{frame}.request, FirstOrderFixedPoints.Pair.diff,
    Fin.sum_univ_succ, Matrix.col_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    <;> (try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero])
    <;> elliptic_arithmetic))

/-- The fundamental coefficient equals the trace of the moving toric insertion. -/
theorem moving_trace : ({scalar(constant)} : Coefficient) =
    ∑ i, PrimitiveElliptic.moving {x} {direction} {state} i := by
  have h := PrimitiveElliptic.moving_sum {x} {direction} {state} 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h]
  simplify_moving_trace

"""
        audits.append("moving_trace")
    else:
        source += f"""
local macro "simplify_tail_trace" : tactic => `(tactic|
  (norm_num [PrimitiveElliptic.eulerState, EquivariantCalibrationReplay.paired,
    EquivariantCalibrationData.{frame}.poly, EquivariantCalibrationData.{frame}.paired,
    Fin.sum_univ_succ, dotProduct, Matrix.col_apply, embed_C, embed_X_zero, embed_X_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    <;> elliptic_arithmetic))

/-- The degree-zero coefficient comes from the class-zero elliptic
component with the raised two-point tail as its state. -/
theorem tail_trace : ({scalar(constant)} : Coefficient) =
    ∑ i, ((EquivariantCalibrationReplay.request {x}).restrictions *ᵥ
      (SemisimpleCalibration.raised {x} 0 {direction}).col {column}) i := by
  have h := PrimitiveElliptic.tail_cotangent {x} {direction} 0 {column}
  rw [EllipticClassicalReplay.cotangent, div_left_inj' (by norm_num : (24 : Coefficient) ≠ 0)] at h
  rw [h]
  simplify_tail_trace

"""
        audits.append("tail_trace")
    return source, audits


def high_comparison(target, direction, column, power, scalar, packet, order):
    """Check both coefficients by contracting the adjacent columns against the fan."""
    _, frame, surface = next(t for t in TARGETS if t[0] == target)
    x = "." + surface
    m = power - 2
    presentation = "PlaneQuantumPairs" if target == "X0" else f"BlowupQuantumIdempotents.{frame}"
    active = []
    weights = []
    rules = []
    for t in range(3):
        addr = (t, "false", "false")
        if addr in order:
            active.append(f"if_pos (show Active {x} {direction} {t} by decide +kernel)")
            i = order.index(addr)
            w = scalar(packet["loci"][i]["weight"])
            weights.append(f"private theorem flag_{t} : tangent {x} {t} = ({w}) := fan_binding_{i}.2.1")
            rules.append(f"flag_{t}")
        else:
            active.append(f"if_neg (show ¬ Active {x} {direction} {t} by decide +kernel)")
    args = f"{x} {direction} {column}"
    value = f"PrimitiveEllipticAllPowers.ordinaryValue {x} {direction} {m} {column}"
    ordinary = rational_text(ordinary_candidate(packet["native_integral"]))
    reduction = (f"    rw [PrimitiveEllipticAllPowers.ordinaryValue_high {x} {direction} {power - 4} {column}]\n"
                 if power >= 4 else "")
    source = f"""
section
open PrimitiveNovikovWindow SmallQuantumGeneratorComparison

theorem primitive_request : request = ⟨1, generator {x} {direction}, [⟨state {x} {column}, {power}⟩]⟩ :=
  by decide +kernel

{chr(10).join(weights)}

local macro "contract_columns" : tactic => `(tactic|
  (simp only [PrimitiveCalibrationPowers.localization, Fin.sum_univ_three, {', '.join(active)}]
   norm_num [PrimitiveCalibrationPowers.placements, SemisimpleCalibration.presentation,
     EquivariantCalibrationReplay.request, {presentation}.presentation,
     {presentation}.pairs, {presentation}.weights, SurfaceFrames.{frame}.request,
     Matrix.col_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
     {', '.join(rules)}] <;> elliptic_arithmetic))

theorem tail_trace : ({scalar(packet['constant'])} : Coefficient) =
    ∑ i, ((EquivariantCalibrationReplay.request {x}).restrictions *ᵥ
      PrimitiveEllipticAllPowers.column {x} {direction} {m+1} {column}) i := by
  rw [EllipticCoverFan.column_trace {args}]
  contract_columns

theorem equivariant_inventory : ({scalar(packet['native_integral'])} : Coefficient) =
    PrimitiveEllipticAllPowers.value {x} {direction} {m} {column} := by
  rw [EllipticCoverFan.value_localization {args}]
  contract_columns

theorem ordinary_native : Specializes ({scalar(packet['native_integral'])} : Coefficient) ({ordinary}) ∧
    SurfaceGenusOne.queryValue? request = some ({ordinary}) := by
  have h : {value} = {ordinary} := by
{reduction}    decide +kernel
  rw [equivariant_inventory, primitive_request, ← h]
  exact ⟨PrimitiveEllipticAllPowers.specializes_value {x} {direction} {m} {column},
    PrimitiveEllipticAllPowers.query_ordinaryValue {x} {direction} {m} {column}⟩
"""
    return source, ["primitive_request", "tail_trace", "equivariant_inventory", "ordinary_native"]


def comparison(target, direction, column, power, scalar, packet, order):
    """Use the primitive graph for the ruling beyond the first packet window."""
    require(target in BASIS and integer(direction) in range(len(BASIS[target]) - 2),
            "Expected a primitive generator direction")
    require(integer(column) in range(len(BASIS[target])) and integer(power) >= 0,
            "Unsupported elliptic state or cotangent power")
    if power < 2:
        source, audits = low_comparison(target, direction, column, power, scalar,
                                         packet["constant"], packet["native_integral"])
    else:
        source, audits = high_comparison(target, direction, column, power, scalar, packet, order)
    ordinary = rational_text(ordinary_candidate(packet["native_integral"]))
    source += f"""
include L in
/-- Specialization of the integrated class using the normalized cotangent volume. -/
theorem ordinary_inventory
    (vol : I.integrate 1 (Fin 1) GenusOnePsi.stableArity (P.psi 1 (Fin 1) GenusOnePsi.stableArity 0) = 1 / 24) :
    Specializes (I.integrate 1 (Fin 1) GenusOnePsi.stableArity (recordedClass U P)) ({ordinary}) ∧
    SurfaceGenusOne.queryValue? request = some ({ordinary}) := by
  rw [integrate_inventory U P L vol]
  exact ordinary_native
"""
    audits.append("ordinary_inventory")
    _, _, surface = next(t for t in TARGETS if t[0] == target)
    x = "." + surface
    bounded = (target, direction) != ("X1", 1)
    r = f"⟨{direction}, by decide⟩"
    hb = f"(curve_mem {x} {r})"
    beta = f"(curve {x} {r}) {hb}"
    geometry = """(Z : StrataRealization C 1 (Fin 1))
    (N : NonseparatingPushforward C I) (H : EllipticRealization Z P U N)"""
    args = f"{x} {direction} {column} U P L Z N H"
    window = f"{x} {column} U P L Z N H {r} {hb}"
    name = "descendant_class_inventory" if power else "semisimple_inventory"
    if power >= 2:
        rhs = f"ellipticHigherClass {x} {direction} {power - 2} {column} Z P"
        proof = f"higher_packet {args} {power - 2}"
    elif not bounded:
        name = "primitive_class_inventory"
        basis = f"(EquivariantCalibrationReplay.request {x}).restrictions"
        rhs = f"PrimitiveElliptic.classValue {x} {direction} U N P 0 ({basis}.col {column})"
        proof = f"primary_graph {args}"
        if power:
            rhs += f""" *
      P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 +
      EllipticClassicalDiagonal.classValue {x} U N P (EllipticClassicalDiagonal.diagonal {x})
        ({basis} *ᵥ (SemisimpleCalibration.raised {x} 0 {direction}).col {column})"""
            proof = f"first_graph {args}"
    elif power:
        rhs = f"ellipticDescendantClass {x} {r} {column} {hb} Z P"
        proof = f"first_packet {window}"
    else:
        rhs = f"(frame {x}).surfaceClass (certified {x}) {beta} 1 Z (fun _ ↦ Pi.single {column} 1)"
        proof = f"primary_packet {window}"
    source += f"""
include L in
/-- Compare the entire submitted class before integration. -/
theorem {name} {geometry} :
    recordedClass U P = {rhs} := by
  rw [canonical_inventory U P]
  exact EllipticCoverFan.{proof}
"""
    audits.append(name)
    if bounded:
        source += f"""
include L in
/-- Integration gives the packet's one-marked stable descendant. -/
theorem descendant_inventory {geometry} :
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity (recordedClass U P) =
      PacketDescendant.descendant (frame {x}) (certified {x}) GenusOnePsi.stableArity Z P I
        (PrimitivePacketTails.calibration {x}) (by decide) {beta} (fun _ ↦ {power})
        (fun _ ↦ Pi.single {column} 1) := by
  rw [canonical_inventory U P]
  exact EllipticCoverFan.integrate_packet {window} {power}
"""
        audits.append("descendant_inventory")
    return source + "\nend\n", audits

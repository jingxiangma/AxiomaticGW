#!/usr/bin/env python3
"""Replay all native primitive genus-two one-marked descendants at power four."""
import hashlib

from export_admcycles_certificate import rational, rational_text
from export_gkm_certificate import polynomial_text
from gkm_genus_two_degree_zero import query_text
from gkm_regular_fraction_table import indexed_array
from gkm_report_cli import report_cli
from gkm_small_quantum_generators import BASIS
from gkm_three_point_descendants import TARGETS, read_report

KIND = "gkm_localization.genus_two_primitive_quartic"
REQUESTS = {
    target: [(tuple(int(k == d) for k in range(rank)), (4,), (label,))
             for d in range(rank) for label in basis]
    for target, basis in BASIS.items() for rank in [len(basis) - 2]
}


def emit_direction(target, ns, surface, direction, indexed):
    x = "." + surface
    basis = BASIS[target]
    degree = tuple(int(k == direction) for k in range(len(basis) - 2))
    rows = [indexed[degree, (4,), (label,)] for label in basis]
    lines = [f"namespace {ns}.Generator{direction}", ""]
    for name, typ, values in [
        ("requests", f"SurfaceQuery {x}", [query_text(c) for c in rows]),
        *((name, "Polynomial", [polynomial_text(c["equivariant"][key], ring=True) for c in rows])
          for name, key in [("numerators", "numerator"), ("denominators", "denominator")]),
        ("ordinary", "ℚ", [rational_text(rational(c["ordinary"])) for c in rows]),
    ]:
        if len(set(values)) == 1:
            lines += [f"def {name} (_ : Index {x}) : {typ} := {values[0]}", ""]
        else:
            lines += [f"def {name} (i : Index {x}) : {typ} :=",
                      indexed_array(values, typ, 1), ""]
    lines += [f"theorem frame (j : Index {x}) :",
              f"    requests j = ⟨2, generator {x} {direction}, [⟨state {x} j, 4⟩]⟩ := by",
              "  fin_cases j <;> decide +kernel", "",
              f"def equivariant (j : Index {x}) : Coefficient :=",
              "  embed (numerators j) / embed (denominators j)", "",
              f"theorem regular (j : Index {x}) : atZero (denominators j) ≠ 0 := by",
              "  fin_cases j <;> norm_num [denominators, atZero]", "",
              f"theorem specializes (j : Index {x}) : Specializes (equivariant j) (ordinary j) := by",
              "  refine ⟨numerators j, denominators j, regular j, rfl, ?_⟩",
              "  fin_cases j <;> norm_num [numerators, denominators, ordinary, atZero]", ""]
    if target == "X0" or (target == "X1" and direction == 1):
        fallback = ("BelorousskiPandharipande.planeQueryValue?" if target == "X0"
                    else "SurfaceGenusTwoBlowupDescendants.queryValue? 0")
        lines += [f"theorem ordinary_replay (j : Index {x}) :",
                  "    (requests j).dimensionVanishing?.orElse",
                  f"      (fun _ ↦ {fallback} (requests j)) =",
                  "      some (ordinary j) := by",
                  "  fin_cases j"]
        exact = ("PlaneGenusTwoAncestors.descendants_accepted 1" if target == "X0"
                 else "F1FiberOneMarking.accepted 0")
        special = 1 if target == "X0" else 0
        lines += [f"  · exact {exact}" if j == special else "  · decide +kernel"
                  for j in range(len(basis))]
    else:
        lines += [f"theorem ordinary_replay : ∀ j : Index {x},",
                  "    (requests j).dimensionVanishing? = some (ordinary j) := by decide +kernel"]
    prefix = "PlaneQuantumPairs" if target == "X0" else "BlowupQuantumIdempotents." + ns
    lines += ["", "local macro \"wall_row\" : tactic => `(tactic|",
              "  (rw [GenusTwoPrimitiveQuartic.value_walls]"]
    for t in range(3):
        active = target == "X0" or (t == direction if target == "X2" else (t == 0) == (direction == 0))
        lines += [f"   have h{t} : {'' if active else '¬ '}Active {x} {direction} {t} := by decide +kernel"]
    lines += ["   simp [Fin.sum_univ_three, h0, h1, h2]",
              "   norm_num [tangent, fan, wall, CurveConventionCertificate.character,",
              f"     CurveReplay.{ns}.tables, presentation, {prefix}.presentation,",
              f"     {prefix}.weights, {prefix}.pairs,",
              f"     request, SurfaceFrames.{ns}.request, equivariant, numerators, denominators,",
              "     embed_C, embed_X_zero, embed_X_one, Matrix.cons_val_two, Matrix.cons_val_three,",
              "     Matrix.cons_val_four]",
              "   simp only [GenusTwoPrimitiveQuartic.wallValue, GenusTwoPrimitiveQuartic.topWall]",
              "   all_goals try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]",
              "   all_goals ring))", ""]
    for j in range(len(basis)):
        lines += [f"private theorem row{j} : GenusTwoPrimitiveQuartic.value {x} {direction} {j} =",
                  f"    equivariant {j} := by wall_row", ""]
    lines += [f"theorem exact_value (j : Index {x}) :",
              f"    GenusTwoPrimitiveQuartic.value {x} {direction} j = equivariant j := by",
              "  fin_cases j", *(f"  · exact row{j}" for j in range(len(basis))), "",
              f"end {ns}.Generator{direction}", ""]
    return lines


def emit(raw, *, directions=None):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    lines = ["module", "", "public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuarticReduction",
             "public import AxiomaticGW.GKM.Fixtures.F1FiberOneMarkingReplay",
             "public import AxiomaticGW.GKM.Fixtures.PlaneGenusTwoAncestorsDescendantReplay",
             "public import AxiomaticGW.Surfaces.DimensionVanishing", "",
             "/-! # Primitive genus-two fourth descendants in the native toric bases", "",
             "Generated by `scripts/gkm_genus_two_primitive_quartic.py`.",
             "Report SHA256: " + hashlib.sha256(raw).hexdigest(), "-/", "",
             "@[expose] public noncomputable section", "namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuarticReplay",
             "open EquivariantCoefficients EquivariantCalibrationReplay PrimitiveCalibrationEdges",
             "open SemisimpleCalibration", "open SmallQuantumGeneratorComparison (generator state)",
             "open BlowupQuantumIdempotents (Index)", ""]
    for target, ns, surface in TARGETS:
        indexed = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped[target]}
        for d in range(len(BASIS[target]) - 2):
            if directions is None or (target, d) in directions:
                lines += emit_direction(target, ns, surface, d, indexed)
    return "\n".join(lines + ["end AxiomaticGW.GKM.GenusTwoPrimitiveQuarticReplay", ""])


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)

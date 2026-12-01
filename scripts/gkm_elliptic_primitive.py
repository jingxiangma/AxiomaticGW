#!/usr/bin/env python3
"""Explore and replay primitive one-marked elliptic primary and descendant degrees."""
import hashlib

from export_admcycles_certificate import rational, rational_text
from export_gkm_certificate import polynomial_text
from gkm_elliptic_classical import table
from gkm_genus_two_degree_zero import query_text
from gkm_report_cli import report_cli
from gkm_small_quantum_generators import BASIS
from gkm_three_point_descendants import TARGETS, read_report

KIND = "gkm_localization.elliptic_primitive"
REQUESTS = {
    target: [(tuple(int(k == d) for k in range(rank)), (power,), (label,))
             for d in range(rank) for power in range(4) for label in basis]
    for rank, (target, basis) in enumerate(BASIS.items(), 1)
}


def direction_source(target, namespace, surface, direction, indexed):
    x = "." + surface
    cls = tuple(int(k == direction) for k in range(len(BASIS[target]) - 2))
    rows = [[indexed[cls, (p,), (j,)] for j in BASIS[target]] for p in range(4)]
    lines = [f"namespace {namespace}.Generator{direction}", ""]
    lines += table("requests", x, f"SurfaceQuery {x}", [[query_text(c) for c in row] for row in rows])
    lines += [f"theorem frame : ∀ (p : Fin 4) (j : Index {x}),",
              f"    requests p j = ⟨1, generator {x} {direction}, [⟨state {x} j, p.val⟩]⟩ := by",
              "  decide +kernel", ""]
    for name, field in (("numerators", "numerator"), ("denominators", "denominator")):
        lines += table(name, x, "Polynomial", [[polynomial_text(c["equivariant"][field], ring=True)
                                               for c in row] for row in rows])
    lines += table("ordinary", x, "ℚ", [[rational_text(rational(c["ordinary"])) for c in row] for row in rows])
    lines += [f"def equivariant (p : Fin 4) (j : Index {x}) : Coefficient :=",
              "  embed (numerators p j) / embed (denominators p j)", "",
              f"theorem regular (p : Fin 4) (j : Index {x}) : atZero (denominators p j) ≠ 0 := by",
              "  fin_cases p <;> fin_cases j <;> norm_num [denominators, atZero]", "",
              f"theorem specializes (p : Fin 4) (j : Index {x}) :",
              "    Specializes (equivariant p j) (ordinary p j) := by",
              "  refine ⟨numerators p j, denominators p j, regular p j, rfl, ?_⟩",
              "  fin_cases p <;> fin_cases j <;> norm_num [numerators, denominators, ordinary, atZero]", "",
              f"theorem ordinary_replay : ∀ (p : Fin 4) (j : Index {x}),",
              "    SurfaceGenusOne.queryValue? (requests p j) = some (ordinary p j) := by decide +kernel", "",
              f"theorem primary_accepted (j : Index {x}) :",
              f"    primary {x} {direction} 0 ((request {x}).restrictions.col j) = equivariant 0 j := by",
              "  rw [primary_eq]",
              "  fin_cases j <;> norm_num [equivariant, numerators, denominators, embed_C, embed_X_zero,",
              "    embed_X_one]", "",
              f"theorem diagonal_iff (c : Index {x} → Coefficient) :",
              f"    (∀ j, primary {x} {direction} c ((request {x}).restrictions.col j) =",
              "      equivariant 0 j) ↔",
              "      c = 0 := by",
              "  constructor", "  · intro h",
              f"    exact unique_diagonal {x} {direction} c 0 fun j ↦ (h j).trans (primary_accepted j).symm",
              "  · rintro rfl", "    exact primary_accepted", "",
              f"theorem descendant_accepted (j : Index {x}) :",
              f"    descendant {x} {direction} j = equivariant 1 j := by",
              "  rw [descendant_eq]",
              "  fin_cases j <;>"]
    pres = "PlaneQuantumPairs" if target == "X0" else "BlowupQuantumIdempotents." + namespace
    lines += ["    norm_num [presentation, request, c1, paired, equivariant, numerators, denominators,",
              f"      {pres}.presentation, {pres}.pairs,",
              f"      {pres}.weights, SurfaceFrames.{namespace}.request,",
              f"      EquivariantCalibrationData.{namespace}.c1, EquivariantCalibrationData.{namespace}.poly,",
              f"      EquivariantCalibrationData.{namespace}.paired, FirstOrderFixedPoints.Pair.diff,",
              "      Fin.sum_univ_succ, dotProduct, Matrix.col_apply, embed_C, embed_X_zero, embed_X_one,",
              "      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]"]
    if not (target == "X1" and direction == 1):
        lines += ["  all_goals field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]",
                  "  all_goals ring"]
    for power, name in ((2, "quadratic"), (3, "cubic")):
        lines += ["", f"theorem {name}_accepted (j : Index {x}) :",
                  f"    higher {x} {direction} {power-2} j = equivariant {power} j := by",
                  "  rw [higher_eq]",
                  "  fin_cases j <;>",
                  "    norm_num [eulerState, c1, paired, equivariant, numerators, denominators,",
                  f"      EquivariantCalibrationData.{namespace}.c1, EquivariantCalibrationData.{namespace}.poly,",
                  f"      EquivariantCalibrationData.{namespace}.paired,",
                  "      Fin.sum_univ_succ, dotProduct, Matrix.col_apply, embed_C, embed_X_zero, embed_X_one,",
                  "      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]"]
        if (target, power) != ("X0", 2):
            lines += ["  all_goals field_simp", "  all_goals ring"]
    return lines + ["", f"end {namespace}.Generator{direction}", ""]


def emit(raw, *, targets=None):
    _, grouped = read_report(raw, requests=REQUESTS, genus=1, kind=KIND)
    lines = ["module", "", "public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticHigher",
             "public import AxiomaticGW.Surfaces.GenusOneDescendants", "",
             "/-! # One-marked genus-one comparison at the six primitive classes",
             "", "Generated by `scripts/gkm_elliptic_primitive.py`.",
             "Report SHA256: " + hashlib.sha256(raw).hexdigest(),
             "The descendant includes the contracted two-point tail and the moving elliptic trace.",
             "-/", "", "@[expose] public section", "namespace AxiomaticGW.GKM.PrimitiveEllipticReplay",
             "open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration PrimitiveElliptic",
             "open BlowupQuantumIdempotents (Index)", "open SmallQuantumGeneratorComparison (generator state)",
             "noncomputable section", ""]
    for target, namespace, surface in TARGETS:
        if targets is None or target in targets:
            indexed = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped[target]}
            for direction in range(len(BASIS[target]) - 2):
                lines.extend(direction_source(target, namespace, surface, direction, indexed))
    return "\n".join(lines + ["end", "end AxiomaticGW.GKM.PrimitiveEllipticReplay", ""])


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=1, kind=KIND, emit=emit)

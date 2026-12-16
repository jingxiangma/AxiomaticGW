#!/usr/bin/env python3
"""Compare the native genus-two primitive descendants at cotangent powers five and six."""
import hashlib

from export_admcycles_certificate import rational, rational_text
from export_gkm_certificate import polynomial_text
from gkm_elliptic_classical import table
from gkm_genus_two_degree_zero import query_text
from gkm_report_cli import report_cli
from gkm_small_quantum_generators import BASIS
from gkm_three_point_descendants import TARGETS, read_report

KIND = "gkm_localization.genus_two_primitive_high"
REQUESTS = {
    target: [(tuple(int(k == d) for k in range(rank)), (power,), (label,))
             for d in range(rank) for power in (5, 6) for label in basis]
    for rank, (target, basis) in enumerate(BASIS.items(), 1)
}


def direction_source(target, ns, surface, d, indexed):
    x = "." + surface
    degree = tuple(int(i == d) for i in range(len(BASIS[target]) - 2))
    rows = [[indexed[degree, (p,), (label,)] for label in BASIS[target]] for p in (5, 6)]
    lines = [f"namespace {ns}.Generator{d}", "",
             "/-- Native one-marked requests at cotangent powers five and six. -/"]
    lines += table("requests", x, f"SurfaceQuery {x}", [[query_text(c) for c in row] for row in rows])
    lines += [f"theorem frame : ∀ (m : Fin 2) (j : Index {x}),",
              f"    requests m j = ⟨2, generator {x} {d}, [⟨state {x} j, m.val+5⟩]⟩ := by",
              "  decide +kernel", ""]
    for name, field in (("numerators", "numerator"), ("denominators", "denominator")):
        lines.append(f"/-- The two-character {field} of each archived localization value. -/")
        lines += table(name, x, "Polynomial", [[polynomial_text(c["equivariant"][field], ring=True)
                                               for c in row] for row in rows])
    lines.append("/-- Ordinary specialization indexed by cotangent power and toric basis state. -/")
    lines += table("ordinary", x, "ℚ", [[rational_text(rational(c["ordinary"])) for c in row] for row in rows])
    lines += ["/-- The native fraction in the localized character field. -/",
              f"def equivariant (m : Fin 2) (j : Index {x}) : Coefficient :=",
              "  embed (numerators m j) / embed (denominators m j)", "",
              f"theorem specializes (m : Fin 2) (j : Index {x}) :",
              "    Specializes (equivariant m j) (ordinary m j) := by",
              "  refine ⟨numerators m j, denominators m j, ?_, rfl, ?_⟩",
              "  all_goals fin_cases m <;> fin_cases j <;> norm_num [numerators, denominators, ordinary, atZero]",
              ""]
    if target == "X0":
        lines += [f"theorem ordinary_replay (m : Fin 2) (j : Index {x}) :",
                  "    ((requests m j).dimensionVanishing?.orElse",
                  "      (fun _ ↦ BelorousskiPandharipande.planeQueryValue? (requests m j))) =",
                  "      some (ordinary m j) := by",
                  "  fin_cases m <;> fin_cases j",
                  "  · exact PlaneGenusTwoAncestors.descendants_accepted 0",
                  "  all_goals decide +kernel", ""]
    else:
        lines += [f"theorem ordinary_replay : ∀ (m : Fin 2) (j : Index {x}),",
                  "    (requests m j).dimensionVanishing? = some (ordinary m j) := by decide +kernel", ""]
    presentation = "PlaneQuantumPairs" if target == "X0" else "BlowupQuantumIdempotents." + ns
    active = [True] * 3 if target == "X0" else [
        (t == d if target == "X2" else (t == 0) == (d == 0)) for t in range(3)
    ]
    lines += [f"private theorem walls (m : ℕ) (j : Index {x}) :",
              f"    GenusTwoPrimitiveHigh.value {x} {d} m j ="]
    def wall_term(t):
        return [f"      let p := (presentation {x}).pairs {t}",
                f"      let w := PrimitiveCalibrationEdges.tangent {x} {t}",
                f"      let r := request {x}",
                f"      GenusTwoPrimitiveHigh.highWall ((presentation {x}).weights {d} {t} * w) w",
                "        (r.euler p.left) (r.tangentSum p.left) (r.euler p.right) (r.tangentSum p.right)",
                "        (r.restrictions p.left j) (r.restrictions p.right j) m"]
    active_terms = [wall_term(t) for t, on in enumerate(active) if on]
    for n, term in enumerate(active_terms):
        term[0] = "    (" + term[0].lstrip()
        term[-1] += ")" + (" +" if n < len(active_terms) - 1 else " := by")
        lines += term
    lines += [f"  rw [GenusTwoPrimitiveHigh.value_walls {x} {d} m j]",
              *(f"  have h{t} : {'' if on else '¬ '}Active {x} {d} {t} := by decide +kernel"
                for t, on in enumerate(active)),
              "  simp [Fin.sum_univ_three, h0, h1, h2]", "",
              "local macro \"native_row\" : tactic => `(tactic|",
              "  (rw [walls]",
              "   norm_num [PrimitiveCalibrationEdges.tangent, fan, wall, CurveConventionCertificate.character,",
              f"     CurveReplay.{ns}.tables, presentation, {presentation}.presentation,",
              f"     {presentation}.weights, {presentation}.pairs,",
              f"     request, SurfaceFrames.{ns}.request, equivariant, numerators, denominators,",
              "     embed_C, embed_X_zero, embed_X_one, Matrix.cons_val_two, Matrix.cons_val_three,",
              "     Matrix.cons_val_four]",
              "   simp only [GenusTwoPrimitiveHigh.highWall, GenusTwoPrimitiveHigh.endpoint, pow_zero,",
              "     pow_one, zero_pow (by decide : 1 ≠ 0), mul_zero, zero_mul, one_mul, mul_one,",
              "     sub_zero, add_zero]",
              "   all_goals try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]",
              "   all_goals ring))", ""]
    for m in range(2):
        for j in range(len(BASIS[target])):
            lines += [f"private theorem row{m}_{j} : GenusTwoPrimitiveHigh.value {x} {d} {m} {j} =",
                      f"    equivariant {m} {j} := by native_row", ""]
    lines += [f"theorem exact_value (m : Fin 2) (j : Index {x}) :",
              f"    GenusTwoPrimitiveHigh.value {x} {d} m.val j = equivariant m j := by",
              "  fin_cases m <;> fin_cases j"]
    lines += [f"  · exact row{m}_{j}" for m in range(2) for j in range(len(BASIS[target]))]
    lines += ["", f"end {ns}.Generator{d}", ""]
    return lines


def emit(raw, *, directions=None):
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    lines = ["module", "", "public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighReduction",
             "public import AxiomaticGW.GKM.Fixtures.PlaneGenusTwoAncestorsDescendantReplay",
             "public import AxiomaticGW.Surfaces.DimensionVanishing", "",
             "/-! # Native genus-two primitive descendants at powers five and six", "",
             "Generated by `scripts/gkm_genus_two_primitive_high.py`.",
             "Report SHA256: " + hashlib.sha256(raw).hexdigest(), "-/", "",
             "@[expose] public noncomputable section", "namespace AxiomaticGW.GKM.GenusTwoPrimitiveHighReplay",
             "open EquivariantCoefficients EquivariantCalibrationReplay PrimitiveCalibrationEdges",
             "open PrimitiveCalibrationPowers SemisimpleCalibration",
             "open SmallQuantumGeneratorComparison (generator state)", "open BlowupQuantumIdempotents (Index)", ""]
    for target, ns, surface in TARGETS:
        indexed = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped[target]}
        for d in range(len(BASIS[target]) - 2):
            if directions is not None and (target, d) not in directions:
                continue
            lines.extend(direction_source(target, ns, surface, d, indexed))
    return "\n".join(lines + ["end AxiomaticGW.GKM.GenusTwoPrimitiveHighReplay", ""])


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)

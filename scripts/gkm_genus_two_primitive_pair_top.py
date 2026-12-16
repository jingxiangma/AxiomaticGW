#!/usr/bin/env python3
"""Compare six primitive two-marked genus-two descendants at each of six ordered power splits."""
import hashlib

from export_admcycles_certificate import rational, rational_text
from export_gkm_certificate import polynomial_text
from gkm_genus_two_degree_zero import query_text
from gkm_regular_fraction_table import indexed_array
from gkm_report_cli import report_cli
from gkm_small_quantum_generators import BASIS
from gkm_three_point_descendants import TARGETS, read_report


KIND = "gkm_localization.genus_two_primitive_pair_top"
PAIRS = {"X0": [("unit", "H")],
         "X1": [("unit", "E1"), ("unit", "unit")],
         "X2": [("H", "E1"), ("unit", "E2"), ("E1", "E2")]}
REQUESTS = {
    target: [(tuple(int(i == direction) for i in range(len(pairs))), (r, 5-r),
              pair if r <= 2 else tuple(reversed(pair)))
             for direction, pair in enumerate(pairs) for r in range(6)]
    for target, pairs in PAIRS.items()
}


def emit_direction(target, ns, surface, d, cases, *, rows=range(6)):
    x = "." + surface
    a, b = [BASIS[target].index(s) for s in PAIRS[target][d]]
    count = len(cases)
    prefix = "PlaneQuantumPairs" if target == "X0" else f"BlowupQuantumIdempotents.{ns}"
    lines = [f"namespace {ns}.Generator{d}", ""]
    for name, typ, vals, description in [
        ("requests", f"SurfaceQuery {x}", [query_text(c) for c in cases],
         "Full incoming curve and both ordered insertions at every power split."),
        ("numerators", "Polynomial", [polynomial_text(c["equivariant"]["numerator"], ring=True) for c in cases],
         "Native numerator in the two torus characters."),
        ("denominators", "Polynomial", [polynomial_text(c["equivariant"]["denominator"], ring=True) for c in cases],
         "Denominator of the submitted rational function."),
        ("ordinary", "ℚ", [rational_text(rational(c["ordinary"])) for c in cases],
         "Native ordinary specialization for the same ordered request."),
    ]:
        lines.append(f"/-- {description} -/")
        if len(set(vals)) == 1:
            lines += [f"def {name} (_ : Fin {count}) : {typ} := {vals[0]}", ""]
        else:
            array = indexed_array(vals, typ, 1).replace("] : Array", "] :\n    Array")
            lines += [f"def {name} (i : Fin {count}) : {typ} :=", array, ""]
    lines += ["/-- The full pair of restrictions is reversed along with the cotangent powers. -/",
              f"def first (r : Fin 6) : Index {x} := if r.val ≤ 2 then {a} else {b}", "",
              "/-- The second basis insertion remembers the same marking order as the report. -/",
              f"def second (r : Fin 6) : Index {x} := if r.val ≤ 2 then {b} else {a}", "",
              "/-- Two-character fraction at the specified pair of cotangent powers. -/",
              "def equivariant (r : Fin 6) : Coefficient := embed (numerators r) / embed (denominators r)", "",
              f"theorem frame (r : Fin 6) : requests r = ⟨2, generator {x} {d},",
              f"    [⟨state {x} (first r), r.val⟩, ⟨state {x} (second r), 5-r.val⟩]⟩ := by",
              "  revert r", "  decide +kernel", "",
              "theorem specializes (r : Fin 6) : Specializes (equivariant r) (ordinary r) := by",
              "  refine ⟨numerators r, denominators r, ?_, rfl, ?_⟩",
              "  · fin_cases r <;> norm_num [denominators, atZero]",
              "  · fin_cases r <;> norm_num [numerators, denominators, ordinary, atZero]", ""]
    lines += ['local macro "pair_row" : tactic => `(tactic|',
              "  (rw [value_edges]"]
    for t in range(3):
        active = target == "X0" or (t == d if target == "X2" else (t == 0) == (d == 0))
        lines += [f"   have h{t} : {'' if active else '¬ '}Active {x} {d} {t} := by decide +kernel"]
    lines += ["   norm_num [localization, Fin.sum_univ_three, h0, h1, h2, Finset.sum_range_succ,",
              "     first, second, placements, topWall,",
              "     eulerWeight, GenusTwoPairHodgeMoments.coefficient,",
              "     PrimitiveCalibrationEdges.tangent, fan, wall, CurveConventionCertificate.character,",
              f"     CurveReplay.{ns}.tables, presentation, {prefix}.presentation,",
              f"     {prefix}.weights, {prefix}.pairs,",
              f"     request, SurfaceFrames.{ns}.request, equivariant, numerators, denominators,",
              "     embed_C, embed_X_zero, embed_X_one, Matrix.col_apply, Matrix.cons_val_two,",
              "     Matrix.cons_val_three, Matrix.cons_val_four]",
              "   all_goals field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]",
              "   all_goals ring))", ""]
    for r in rows:
        statement = f"private theorem row{r} : value {x} {d} (first {r}) (second {r}) {r} ="
        if r > 2 and 5-r in rows:
            k = 5-r
            lines += [statement, f"    equivariant {r} := by",
                      f"  exact (value_swap {x} {d} (first {k}) (second {k}) {k}).trans",
                      f"    (row{k}.trans (by rfl))", ""]
        else:
            lines += [statement, f"    equivariant {r} := by pair_row", ""]
    if list(rows) == list(range(6)):
        lines += [f"theorem exact_value (r : Fin 6) : value {x} {d} (first r) (second r) r =",
                  "    equivariant r := by", "  fin_cases r"]
        lines.extend(f"  · exact row{r}" for r in rows)
    return lines + ["", f"end {ns}.Generator{d}", ""]


def emit(raw, *, directions=None, rows=range(6)):
    rows = tuple(rows)
    _, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    lines = ["/-", "Copyright (c) 2026 JMA. All rights reserved.",
             "Released under Apache 2.0 license as described in the file LICENSE.",
             "Authors: JMA", "-/", "module", "",
             "public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitivePairWalls", "",
             "/-! # Native primitive genus-two descendants at two marked points",
             "", "Generated by `scripts/gkm_genus_two_primitive_pair_top.py`.",
             "Report SHA256: " + hashlib.sha256(raw).hexdigest(), "-/", "",
             "@[expose] public noncomputable section", "namespace AxiomaticGW.GKM.GenusTwoPrimitivePairNativeReplay",
             "open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration",
             "open PrimitiveCalibrationEdges PrimitiveCalibrationPowers GenusTwoPrimitivePair",
             "open SmallQuantumGeneratorComparison (generator state)", "open BlowupQuantumIdempotents (Index)", ""]
    for target, ns, surface in TARGETS:
        table = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c for c in grouped[target]}
        for d in range(len(PAIRS[target])):
            if directions is None or (target, d) in directions:
                cases = [table[q] for q in REQUESTS[target][6*d:6*(d+1)]]
                lines.extend(emit_direction(target, ns, surface, d, cases, rows=rows))
    return "\n".join(lines + ["end AxiomaticGW.GKM.GenusTwoPrimitivePairNativeReplay", ""])


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit)

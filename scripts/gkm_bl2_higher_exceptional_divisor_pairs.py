#!/usr/bin/env python3
"""Localize the 26 ordered divisor pairs on the plane-degree-zero face at energies three and four."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import check_gkm_inputs as codec
from export_admcycles_certificate import rational_text
from gkm_hodge_reduction import DIRECT_CONTROLS, KIND as REDUCED_KIND, SEEDS
from gkm_hodge_vertex_certificate import rows as vertex_rows
from gkm_regular_fraction_table import ordered_surface_frame
from gkm_report_cli import explore_report, report_cli
from gkm_three_point_descendants import read_report

KIND = "gkm_localization.bl2_higher_exceptional_divisor_pairs"
NAMESPACE = "BlowupTwoHigherExceptionalDivisorReplay"
ENTRIES = ([(a, e-a, "H") for e in (3, 4) for a in range(e+1)] +
           [(3, 0, "E2"), (0, 3, "E1"), (4, 0, "E2"), (0, 4, "E1")])
REQUESTS = {"X0": [], "X1": [], "X2": [
    ((a, b, 0), powers, (label, label))
    for a, b, label in ENTRIES for powers in ((0, a+b+1), (a+b+1, 0))
]}
SHIFTED = [q for q in REQUESTS["X2"] if q[0][1] == 0 and q[2] == ("H", "H")]
DIRECT = {"X0": [], "X1": [], "X2": [q for q in REQUESTS["X2"] if q not in SHIFTED]}


def request_key(c):
    return tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])


def assemble(direct, controls):
    packet, _ = read_report(direct, requests=DIRECT, genus=2, kind=KIND)
    by_key = {request_key(c): c for c in packet["cases"]}
    reduced = {"kind": REDUCED_KIND, "unit_controls": [], "vertices_by_degree": {}}
    for data in controls:
        case, = data["localization"]["cases"]
        key = request_key(case)
        requests = {"X0": [], "X1": [], "X2": [key]}
        read_report(json.dumps(data["localization"]), requests=requests, genus=2, kind=REDUCED_KIND)
        codec.require(data["kind"] == REDUCED_KIND and data["source"] == packet["source"] and
                      data["environment"] == packet["environment"], "Changed vertex provenance")
        for field in ("seeds", "direct_controls"):
            codec.require(reduced.setdefault(field, data[field]) == data[field], "Inconsistent vertex inputs")
        degree = str(key[0][0])
        vertices = reduced["vertices_by_degree"].setdefault(degree, data["vertices"])
        codec.require(vertices == data["vertices"], "Different signatures for the two orders or unit controls")
        if key[2] == ("H", "H"):
            codec.require(key in SHIFTED and key not in by_key, "Unexpected shifted hyperplane")
            by_key[key] = case
        else:
            reduced["unit_controls"].append(case)
    packet["cases"] = [by_key[q] for q in REQUESTS["X2"]]
    reduced["unit_controls"].sort(key=request_key)
    packet["vertex_reduction"] = reduced
    return (json.dumps(packet, sort_keys=True, indent=2) + "\n").encode()


def explore_bl2(producer, requests, genus, kind):
    """Use unchanged native graph sums; reduce higher-genus vertex integrals on the shifted axis."""
    direct = explore_report(producer, DIRECT, genus, kind)
    script = Path(__file__).with_name("gkm_hodge_reduction.py")
    controls = []
    with tempfile.TemporaryDirectory() as directory:
        query_path = Path(directory) / "query.json"
        for label in ("H", "unit"):
            for beta, powers, _ in SHIFTED:
                query = {"target": "X2", "genus": genus, "class": beta,
                         "insertions": [[label, p] for p in powers]}
                query_path.write_text(json.dumps(query))
                output = Path(directory) / f"query-{len(controls)}.json"
                subprocess.run([sys.executable, "-B", str(script), "--producer", str(producer),
                                "--query", str(query_path), "--output", str(output)], check=True)
                controls.append(json.loads(output.read_bytes()))
    return assemble(direct, controls)


def vertex_certificate(reduced):
    codec.require(reduced["kind"] == REDUCED_KIND and set(vertex_rows(reduced["seeds"])) == set(SEEDS),
                  "Missing normalized genus-two seeds")
    codec.require(reduced["direct_controls"] ==
                  [{"lambda": list(ls), "psi": list(psis)} for ls, psis in DIRECT_CONTROLS],
                  "Changed direct admcycles controls")
    units = [(b, p, ("unit", "unit")) for b, p, _ in SHIFTED]
    unit_rows = reduced["unit_controls"]
    codec.require(len(unit_rows) == len(units) and set(map(request_key, unit_rows)) == set(units) and
                  all(c["genus"] == 2 and c["target"] == "X2" and c["ordinary"] == [0, 1] and
                      codec.polynomial(c["equivariant"]["numerator"]) == {} and
                      codec.polynomial(c["equivariant"]["denominator"]) == codec.ONE for c in unit_rows),
                  "Changed unit replacement integral")
    ledgers = reduced["vertices_by_degree"]
    codec.require(set(ledgers) == {"3", "4"}, "Missing degree-specific Hodge signatures")
    vertices = vertex_rows(ledgers["4"])
    lower = vertex_rows(ledgers["3"])
    codec.require(len(vertices) == 153 and len(lower) == 90 and lower.items() <= vertices.items(),
                  "Incomplete or inconsistent original Hodge signatures")
    lines = ["set_option maxHeartbeats 1000000 in",
             "-- Elaborating all 161 rational entries in one list exceeds the default heartbeat budget.",
             "/-- The native genus-two Hodge seeds and every distinct rational vertex moment used",
             "by the shifted-axis graphs and their unit controls. -/",
             "def vertexMoments : List (Fin 3 × Fin 3 × List ℕ × ℚ) := ["]
    records = list(vertex_rows(reduced["seeds"]).items()) + list(vertices.items())
    lines += ["    " + ",\n    ".join(f"({i}, {j}, {list(p)}, {rational_text(v)})"
                                      for ((i, j), p), v in records) + "]", "",
              "/-- Each incoming rational moment agrees with the certified string/dilaton evaluator. -/",
              "theorem vertices_checked : vertexMoments.all ExceptionalGenusTwoVertexValues.agrees = true :=",
              "  by decide +kernel", "",
              "/-- Geometric evaluation of every recorded moment under the genus-two forgetful",
              "equations and the eight fixed admcycles seed values. -/",
              "theorem vertex_sound (i j : Fin 3) (hij : i ≤ j) (p : List ℕ) (v : ℚ)",
              "    (hr : (i, j, p, v) ∈ vertexMoments) (V : List ℕ → ℚ)",
              "    (h : GenusTwoVertexHodgeReduction.Recurrences i j V)",
              "    (hs : ∀ ps (hk : ((i : ℕ), (j : ℕ), ps) ∈ GenusTwoVertexHodgeReduction.seeds),",
              "      ExceptionalGenusTwoVertexValues.seed ⟨_, hk⟩ = V ps) : V p = v := by",
              "  have hv := List.all_eq_true.mp vertices_checked _ hr",
              "  simpa only [ExceptionalGenusTwoVertexValues.agrees, dif_pos hij, decide_eq_true_eq,",
              "    GenusTwoVertexHodgeReduction.evaluate_sound _ i j hij V h hs] using hv", ""]
    return "\n".join(lines)


def emit(raw):
    report, grouped = read_report(raw, requests=REQUESTS, genus=2, kind=KIND)
    by_key = {(tuple(c["class"]), tuple(c["powers"]), tuple(c["labels"])): c
              for c in grouped["X2"]}
    source = ordered_surface_frame(raw, [by_key[q] for q in REQUESTS["X2"]], lean_target=".blowupTwo",
                                   namespace=NAMESPACE, title="Higher exceptional divisor pairs on Bl₂",
                                   generator="gkm_bl2_higher_exceptional_divisor_pairs.py")
    source = source.replace("public import AxiomaticGW.Surfaces.Queries",
                            "public import AxiomaticGW.GKM.Fixtures.BlowupTwoHigherExceptionalDivisorSupport\n"
                            "public import AxiomaticGW.GKM.Fixtures.ExceptionalGenusTwoVertexValues\n"
                            "public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoHigherExceptionalDivisorPairs")
    source = source.replace("] : Array (SurfaceQuery", "] :\n    Array (SurfaceQuery")
    end = f"end AxiomaticGW.GKM.{NAMESPACE}"
    extra = """
open ExceptionalMarkedGraphSupport
open CurveReplay.TwoBlowups renaming tables → bl2
open SurfaceFrames.TwoBlowups renaming request → frame

/-- Each of the thirteen class/divisor choices retains the supplied order of the two markings. -/
def row (j : Fin 13 × Bool) : Fin 26 :=
  ⟨2*j.1.val + (if j.2 then 1 else 0), by split <;> omega⟩

/-- The native and ordinary indices select the same ordered geometric request. -/
theorem binding : ∀ j, requests (row j) = BlowupTwoHigherExceptionalDivisorPairs.request j := by
  decide +kernel

/-- The native requests exhaust the ordinary divisor-pair benchmark. -/
theorem native_frame :
    Finset.univ.image requests = Finset.univ.image BlowupTwoHigherExceptionalDivisorPairs.request :=
  by decide +kernel

/-- The independent ordinary divisor equation returns every registered constant. -/
theorem ordinary_replay : ∀ i, SurfaceGenusTwo.exceptionalDivisorPair? (requests i) =
    some (values i) := by decide +kernel

/-- The full two-character fraction vanishes in each of the twenty-six cases. -/
theorem equivariant_zero (i : Fin 26) : equivariant i = 0 := by
  rw [equivariant_eq_ordinary, show values i = 0 from (by decide +kernel : ∀ j, values j = 0) i,
    Rat.cast_zero]

/-- The two first-axis hyperplane sectors have a nonzero per-graph marking product. -/
def firstAxisHyperplanes (i : Fin 26) : Bool :=
  ((requests i).beta 1 == 0) && ((requests i).insertions.head?.map SurfaceInsertion.label ==
    some .hyperplane)

/-- The actual complete marking factor at both marks, including the first-axis lift. -/
theorem support_factor (i : Fin 26) (g : MarkedSupport bl2 (requests i)) :
    insertionFactor (requests i) frame.restrictions g =
      if firstAxisHyperplanes i then x^2 else 0 := by
  fin_cases i
"""
    for entry, (a, b, label) in enumerate(ENTRIES):
        for order in range(2):
            if a and b:
                extra += f"  · exact (BlowupTwoHigherExceptionalDivisorSupport.mixed _ {a} {b}\n"
                extra += "      (by decide) (by decide) (by decide +kernel) g).elim\n"
            elif label == "H":
                axis, degree = (0, a) if a else (1, b)
                extra += f"  · have h := BlowupTwoHigherExceptionalDivisorSupport.hyperplanes {axis} {degree} _\n"
                extra += "      (by decide +kernel) (by decide +kernel) g\n"
                if a:
                    extra += "    exact h\n"
                else:
                    extra += "    change _ = 0\n"
                    extra += "    simpa only [if_neg (by decide : (1 : Fin 2) ≠ 0), zero_pow two_ne_zero] using h\n"
            else:
                axis, degree = (0, a) if a else (1, b)
                extra += f"  · exact (foreign_divisor {axis} {1-axis} (by decide) {degree} (requests {2*entry+order})\n"
                extra += "      (by decide +kernel) (by decide +kernel)).apply g\n"
    extra += """
/-- The graph sum realizes the full native coefficient. On the first axis, the two shifted
hyperplanes leave the unit-insertion sum of degree minus two. Only those rows require regularity. -/
theorem graph_sum_eq (i : Fin 26) {ι : Type*} [Fintype ι] (g : ι → MarkedSupport bl2 (requests i))
    (w : ι → Coefficient)
    (degree : firstAxisHyperplanes i → CharacterDegree (-2) (∑ k, w k))
    (regular : firstAxisHyperplanes i → ∃ c, Specializes (∑ k, w k) c) :
    ∑ k, insertionFactor (requests i) frame.restrictions (g k) * w k = equivariant i := by
  rw [equivariant_zero]
  simp only [support_factor, ← Finset.mul_sum]
  split_ifs with h
  · obtain ⟨c, hc⟩ := regular h
    rw [(degree h).negative_regular (by decide) hc, mul_zero]
  · rw [zero_mul]

"""
    return source.replace(end, extra + vertex_certificate(report["vertex_reduction"]) + "\n" + end)


if __name__ == "__main__":
    report_cli(__doc__, requests=REQUESTS, genus=2, kind=KIND, emit=emit, explorer=explore_bl2)

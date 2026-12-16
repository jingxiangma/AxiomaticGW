#!/usr/bin/env python3
"""Replay the thirty one-marked genus-two supports of 2E on F1 and their constant terms.

The archive contains full source classes. Lean checks the incidence, symmetry
orders, marked restrictions and zero-Hodge, zero-flag coefficient of each
graph, before stabilization. The native integrated factors do not enter amp.
"""

import argparse
import json
from pathlib import Path
import re
import tempfile

from gkm_blowup_primitive_binding import factor_proofs
from gkm_hirzebruch_degrees import oriented
from gkm_hirzebruch_elliptic_replay import _incidence
import gkm_hirzebruch_marked_export as marked
import gkm_novikov_action as exchange
from gkm_packet_descendant import verify_stage
import gkm_semisimple_action as jet
from gkm_stable_locus_factor_lean import literal
from gw_query import LABELS


AUDITS = ("request_binding", "incidence_binding", "archive_index", "complete", "distinct_rows",
          "unique_support", "realized", "symmetry_orders", "multiplicities", "marked_vertex",
          "marked_image", "insertions", "edge_factors", "vertex_factors", "graph_constant")


SUPPORT = """
/-- The ordered flat labels and the full effective coordinates are part of the request. -/
theorem request_binding (j : Fin 4) :
    request j = ⟨2, ![2, 0], [⟨SmallQuantumGeneratorComparison.state X j, 0⟩]⟩ := by
  fin_cases j <;> decide +kernel

/-- The submitted rows retain their original digest order. -/
theorem incidence_binding : rows.Perm HirzebruchTwoMarkedSupport.enumerate := by decide +kernel

/-- Match every oriented address to the literal record in the archive. -/
theorem archive_index (r : Bool) (i : Fin 15) :
    rows[position r i]? = some (incidence r i) := by
  cases r <;> fin_cases i <;> rfl

theorem complete : Complete rows := covers incidence_binding

theorem distinct_rows : rows.Nodup := incidence_binding.nodup_iff.mpr distinct

theorem unique_support {v e : ℕ} (G : FixedGraphSupport CurveReplay.OneBlowup.tables v e)
    (hG : G.degree = ![2, 0]) (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v + 1)
    (marks : Fin 1 → Fin v) :
    ∃! row, row ∈ rows ∧ HirzebruchTwoWindow.Represents G g marks row :=
  covers_unique incidence_binding G hG g hg marks

theorem realized {row : Incidence} (hr : row ∈ rows) :
    ∃ (v e : ℕ) (G : FixedGraphSupport CurveReplay.OneBlowup.tables v e)
      (g : Fin v → ℕ) (marks : Fin 1 → Fin v),
      G.degree = ![2, 0] ∧ (∑ i, g i) + e = v + 1 ∧ HirzebruchTwoWindow.Represents G g marks row :=
  HirzebruchTwoMarkedSupport.realized incidence_binding hr

/-- The image on vertex permutations and the kernel fixing all vertices
distinguish a leaf exchange from a parallel-edge exchange. -/
theorem symmetry_orders (r : Bool) (i : Fin 15) :
    let group := graphSymmetries (incidence r i)
    vertexOrder r i = (group.image Prod.fst).card ∧
    parallelOrder r i = (group.filter fun p ↦ p.1 = 1).card ∧
    deckOrder r i = ((incidence r i).2.map (·.2.2)).prod ∧
    den r i = vertexOrder r i * parallelOrder r i * deckOrder r i := by
  revert r i
  decide +kernel

theorem multiplicities (r : Bool) (i : Fin 15) :
    den r i = symmetryOf (incidence r i) := by
  rw [symmetry_eq]
  revert r i
  decide +kernel

theorem marked_vertex (r : Bool) (i : Fin 15) :
    (incidence r i).1[markedVertex r i]?.map Prod.snd = some ((markedImage r i).val, [1]) := by
  revert r i
  decide +kernel

theorem marked_image (r : Bool) (i : Fin 15) :
    markedImage r i = if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨
      i = 10 ∨ i = 11 ∨ i = 13 then (if r then 3 else 1) else (if r then 1 else 3) := by
  revert r i
  decide +kernel
"""


AMPLITUDE = """
/-- Check all four restrictions at the old mark, including both zero columns. -/
theorem insertions (r : Bool) (i : Fin 15) (j : Fin 4) :
    ins r i j = SurfaceFrames.OneBlowup.request.restrictions (markedImage r i) j := by
  cases r <;> fin_cases i <;> fin_cases j <;>
    simp +decide [ins, markedImage, SurfaceFrames.OneBlowup.request, INS_FACTORS]

theorem edge_factors (r : Bool) (i : Fin 15) :
    edges r i = (incidence r i).2.map fun e ↦ wallFactor e.2.2 := by
  have e₁ : wallFactor 1 = -1 / (x-y)^2 := wallFactor_one false
  have e₂ : wallFactor 2 = 4 * (y + (x-y)/2) / (x-y)^4 := wallFactor_two false
  cases r <;> fin_cases i <;>
    simp +decide [edges, incidence, e₁, e₂, EDGE_FACTORS] <;> clear_factors

/-- The two Hodge indices, flag exponents, tangent normalization and
source coefficient at a single vertex. Unstable vertices have no flag powers. -/
def localConstant (r : Bool) (row : Incidence) (v : (ℕ × ℕ × List ℕ) × ℕ) : LocalData :=
  let p := v.1.2.1
  let w := (wallWeight r : Coefficient)
  let u := if p = (if r then 3 else 1) then w else -w
  let incident := row.2.filter fun e ↦ decide (v.2 = e.1 ∨ v.2 = e.2.1)
  let flags := incident.map fun e ↦ u / e.2.2
  let stable := 2 * v.1.1 + incident.length + v.1.2.2.length > 2
  (0, 0, if stable then List.replicate incident.length 0 else [],
    pointEuler p ^ incident.length, constantSource v.1.1 v.1.2.2.length (pointEuler p) flags)

theorem vertex_factors (r : Bool) (i : Fin 15) :
    vertices r i = (incidence r i).1.zipIdx.map (localConstant r (incidence r i)) := by
  have h₁ : pointEuler 1 = (x-y)*y := pointEuler_near false
  have h₃ : pointEuler 3 = (y-x)*x := pointEuler_near true
  cases r <;> fin_cases i <;>
    simp +decide [vertices, incidence, localConstant, List.zipIdx, constantSource,
      h₁, h₃, wallWeight, ← two_mul, VERTEX_FACTORS] <;> split_ands <;> clear_factors

/-- The source coefficient prior to restriction by a flat state.
The graph and deck factors occur once in the denominator. -/
def amp (r : Bool) (i : Fin 15) : Coefficient :=
  (edges r i).prod * ((vertices r i).map fun t ↦ t.2.2.2.1 * t.2.2.2.2).prod / den r i

theorem graph_constant (r : Bool) (i : Fin 15) :
    amp r i = HirzebruchTwoWindow.graphConstant r (incidence r i) := by
  rw [amp, edge_factors, vertex_factors, List.map_map, multiplicities]
  rfl
"""


def _constant(terms):
    """Select by monomial, independently of term ordering or numerical integral."""
    term, = (t for t in terms if t["hodge"] == [0, 0] and not any(t["flags"]))
    return term


def _source(raw, packet, request, owner):
    rows = [row for _, _, row in marked.ordered_rows(packet)]
    positions = {row["id"]: i for i, row in enumerate(packet["loci"])}
    inputs = [v for row in rows for v in [*row["insertions"], *row["edge_factors"],
              *(t["tangent_normalization"] for t in row["vertex_factors"]),
              *(_constant(terms)["coefficient"] for terms in row["vertex_terms"])]]
    header, scalar, _ = jet.coefficient_source(inputs, [])
    proofs, factors = factor_proofs("\n".join(header), {"request": request}, inputs)

    def vertices(row):
        def entry(terms, factor):
            t = _constant(terms)
            i, j = t["hodge"]
            norm = scalar(factor["tangent_normalization"])
            return f"({i}, {j}, {t['flags']}, {norm}, {scalar(t['coefficient'])})"
        return literal(entry(ts, f) for ts, f in zip(row["vertex_terms"], row["vertex_factors"]))

    def column(name, typ, value):
        return oriented(name, typ, [value(row) for row in rows])

    def simps(table):
        identifiers = set(re.findall(r"\bfactor\d+\b", table))
        return "".join(", " + f for f in factors if f.removesuffix("_characters") in identifiers)

    ins = column("ins", "Fin 4 → Coefficient", lambda row: jet.vector(list(map(scalar, row["insertions"]))))
    edges = column("edges", "List Coefficient", lambda row: literal(map(scalar, row["edge_factors"])))
    local = column("vertices", "List LocalData", vertices)
    amplitude = (AMPLITUDE.replace(", INS_FACTORS", simps(ins)).replace(", EDGE_FACTORS", simps(edges))
                 .replace(", VERTEX_FACTORS", simps(local)))
    labels = jet.vector([LABELS[label] for label in packet["basis"]])
    curve = jet.vector(list(map(str, packet["class"])))
    powers, = packet["powers"]
    return "\n".join([
        "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSupport",
        "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAmplitude",
        "import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison",
        "import Mathlib.Tactic.FinCases", "import Mathlib.Tactic.FieldSimp", "import Mathlib.Tactic.Ring",
        f"namespace {owner}", "open EquivariantCoefficients",
        "open SingleCoverInventory (Incidence)", "open HirzebruchTwoMarkedSupport",
        "open HirzebruchTwoWindow (wallFactor wallFactor_one wallFactor_two wallWeight",
        "  pointEuler pointEuler_near constantSource)",
        "open HirzebruchTwoWindow.TwoMarked (graphSymmetries symmetryOf)",
        "noncomputable section", "set_option maxHeartbeats 4000000",
        f'def archiveSHA256 : String := "{jet.sha(raw)}"',
        "abbrev X := SurfaceTarget.hirzebruchOne",
        "def request (j : Fin 4) : SurfaceQuery X :=",
        f"  ⟨{packet['genus']}, {curve}, [⟨({labels} : Fin 4 → SurfaceBasisLabel X) j, {powers}⟩]⟩",
        "def rows : List Incidence := " + literal(map(_incidence, packet["loci"])),
        column("position", "ℕ", lambda row: str(positions[row["id"]])),
        *(column(name, "ℕ", lambda row: str(row[key])) for name, key in (
            ("vertexOrder", "vertex_order"), ("parallelOrder", "parallel_order"),
            ("deckOrder", "deck_order"), ("den", "automorphism_denominator"),
            ("markedVertex", "marked_vertex"))),
        column("markedImage", "Fin 4", lambda row: str(row["vertices"][row["marked_vertex"]]["image"])),
        SUPPORT, *header, *proofs,
        ins, edges, "abbrev LocalData := ℕ × ℕ × List ℕ × Coefficient × Coefficient", local,
        'local macro "clear_factors" : tactic => `(tactic|',
        '  (field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring))',
        amplitude,
        *(f"#print axioms {owner}.{name}" for name in AUDITS), "end", f"end {owner}", ""])


def prepare(raw, *, request=None, archive_sha256=None):
    """Bind the exact bytes and the complete F1 cubic calibration request."""
    digest = jet.sha(raw)
    if archive_sha256 is not None and archive_sha256 != digest:
        raise ValueError("Wrong marked archive digest")
    if request is None:
        request = exchange.request(marked.TARGET, 3, 2)
    packet = marked.validate(raw, request)
    owner = "AxiomaticGW.GKM.ImportedHirzebruchMarked_" + digest[:16]
    source = _source(raw, packet, request, owner)
    receipt = {key: packet[key] for key in ("target", "class", "genus", "powers", "basis", "native_count",
                                           "frame_sha256", "exporter_sha256", "source")}
    receipt.update(archive_sha256=digest, lean_sha256=jet.sha(source.encode()),
                   scope="marked_support_restrictions_and_constant_monomials",
                   geometric_applicability="required", **{name: owner + "." + name for name in AUDITS})
    return source, [(owner, AUDITS)], receipt


def replay(raw, output, **kwargs):
    """Publish the checked source after Lean accepts every declaration and axiom audit."""
    source, audits, receipt = prepare(raw, **kwargs)
    with tempfile.TemporaryDirectory(prefix="gkm-marked-") as tmp:
        verify_stage(Path(tmp), "MarkedLoci", source, audits)
    output.write_text(source, encoding="utf-8")
    return dict(receipt, kernel_checked=[ns + "." + name for ns, names in audits for name in names])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path, required=True, help="Write the verified Lean certificate")
    parser.add_argument("--archive-sha256", help="Pin the exact primary archive bytes")
    args = parser.parse_args()
    try:
        if args.output.resolve() == args.archive.resolve() or (
                args.output.exists() and args.output.samefile(args.archive)):
            parser.error("Use distinct archive and Lean paths")
        receipt = replay(args.archive.read_bytes(), args.output, archive_sha256=args.archive_sha256)
    except (ValueError, OSError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()

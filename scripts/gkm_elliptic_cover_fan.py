"""Lean bindings for the toric inputs of labelled elliptic covers."""

from check_gkm_inputs import integer, require
from gkm_stable_locus_factor_lean import FRAMES
from gkm_stable_locus_replay import SURFACES


IMPORTS = """import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationEdges
import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport
import AxiomaticGW.GKM.SingleCoverInventory
import AxiomaticGW.GKM.EllipticCoverContribution"""

# Witnesses for PrimitiveCalibrationEdges.wall. Every use is checked against
# both the full curve and the actual ordered endpoint images in Lean.
WALL_INDICES = {"X0": (0, 1, 2), "X1": (2, 0, 3), "X2": (2, 4, 3)}


def fan_tactics(basis):
    return f"""open PrimitiveCalibrationEdges

local macro "fan_frame" : tactic => `(tactic|
  (norm_num [{basis}, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    elliptic_arithmetic))

local macro "fan_weight" : tactic => `(tactic|
  (norm_num [CurveConventionCertificate.character] <;> elliptic_arithmetic))

"""


def toric_facts(query, record, row, frame, scalar, prove):
    """Bind the flag, Euler and tangent sum, labelled restriction product and moving factor."""
    key = query["target"]
    surface, name = SURFACES[key], FRAMES[key]
    direction = query["class"].index(1)
    basis = f"SurfaceFrames.{name}.request"
    weights = "PlaneQuantumPairs" if key == "X0" else f"BlowupQuantumIdempotents.{name}"
    vertices = record["request"]["vertices"]
    q, p = (v["image"] for v in vertices)
    j, = (j for j, edge in enumerate(frame["edges"]) if {edge["source"], edge["target"]} == {p, q})
    edge = frame["edges"][j]
    require(j in WALL_INDICES[key], "The submitted cover is not a primitive fan wall")
    t = WALL_INDICES[key].index(j)
    rev = p == edge["target"]
    w, eu, ts, ins, move = (f"({scalar(row[k])})" for k in
                           ("weight", "euler", "tangent_sum", "insertion", "moving_edge"))
    # Only the outgoing flag changes sign on reversing the wall. Its
    # deformation polynomial is always evaluated in the table orientation.
    vector = "![" + ", ".join(map(str, edge["weight"])) + "]"
    tangent = [f"  have hw : ((fan {surface}).edges (wall {surface} {t})).weight = {vector} :=",
               "    by decide +kernel", "  rw [tangent, hw]"]
    sign = "-" if rev else ""
    weight = prove(f"{sign}tangent {surface} {t} = {w}", [*tangent, "  fan_weight"])
    facts = [weight]
    for field, val in [(f"euler {p}", eu), (f"tangentSum {p}", ts)]:
        facts.append(prove(f"{basis}.{field} = {val}", ["  fan_frame"]))
    restrictions = []
    for mark, (label, _) in enumerate(query["insertions"], start=1):
        point, = (v["image"] for v in vertices if mark in v["marks"])
        restrictions.append(f"{basis}.restrictions {point} {frame['basis'].index(label)}")
    facts.append(prove(" * ".join(restrictions) + f" = {ins}", ["  fan_frame"]))
    facts.append(prove(
        f"SurfaceLocalizationEdge.atEdge? (fan {surface}) (wall {surface} {t}) 1 = some {move}", [
            f"  rw [deformation {surface} {direction} {t} (by decide +kernel)]",
            "  apply congrArg some", *tangent,
            "  norm_num [CurveConventionCertificate.character, SemisimpleCalibration.presentation,",
            f"    {weights}.presentation, {weights}.weights, Matrix.cons_val_two]",
            "  elliptic_arithmetic"]))
    return t, rev, (w, eu, ts, move, ins), facts


def fan_source(query, data, packet, frame, scalar):
    """Check incidence and all five toric factors, including zero restrictions."""
    key = query["target"]
    surface, name = SURFACES[key], FRAMES[key]
    (state, power), = query["insertions"]
    col = frame["basis"].index(state)
    basis = f"SurfaceFrames.{name}.request"
    lines = [fan_tactics(basis) + f"""/-- Evaluate the specific cover in the orientation leaving the genus-one vertex.
The genus-zero endpoint comes first in the native vertex numbering. -/
def fanMatches (inc : SingleCoverInventory.Incidence) (t : Fin 3) (rev : Bool) (elliptic mark : ℕ)
    (f : EllipticCoverContribution.Factors) : Prop :=
  let edge := (fan {surface}).edges (wall {surface} t)
  let p := if rev then edge.target else edge.source
  let q := if rev then edge.source else edge.target
  (elliptic = 1 ∧ mark < 2 ∧ f.retained = (mark == elliptic) ∧
    request.genus = 1 ∧ request.beta = edge.curve ∧
    request.insertions.map (fun a ↦ (ExceptionalMarkedGraphSupport.stateIndex a.label, a.psi)) =
      [({col}, f.power)] ∧
    inc = ([(0, q.val, if mark = 0 then [1] else []),
      (1, p.val, if mark = 1 then [1] else [])], [(0,1,1)])) ∧
  (if rev then -tangent {surface} t else tangent {surface} t) = f.weight ∧
  {basis}.euler p = f.euler ∧ {basis}.tangentSum p = f.tangentSum ∧
  {basis}.restrictions (if mark = 1 then p else q) {col} = f.insertion ∧
  SurfaceLocalizationEdge.atEdge? (fan {surface}) (wall {surface} t) 1 = some f.edge
"""]
    proofs, audits, order = {}, [], []

    def prove(claim, proof):
        if claim not in proofs:
            label = f"fan_fact_{len(proofs)}"
            proofs[claim] = label
            lines.extend([f"private theorem {label} : {claim} := by", *proof, ""])
        return proofs[claim]

    require(len(data["loci"]) == len(packet["loci"]), "Cover count mismatch")
    for i, (record, row) in enumerate(zip(data["loci"], packet["loci"])):
        e, m = integer(row["elliptic_vertex"]), integer(row["marked_vertex"])
        t, rev, (w, eu, ts, move, ins), facts = toric_facts(query, record, row, frame, scalar, prove)
        label = f"fan_binding_{i}"
        lines.extend([f"def factors{i} : EllipticCoverContribution.Factors :=",
                      f"  ⟨{str(m == e).lower()}, {power}, {w}, {eu}, {ts}, {move}, {ins}⟩", "",
                      f"theorem {label} : fanMatches (incidences[{i}]'(by decide)) {t} {str(rev).lower()} {e} {m} factors{i} :=",
                      "  ⟨by decide +kernel, " + ", ".join(facts) + "⟩", ""])
        audits.append(label)
        order.append((t, str(rev).lower(), str(m == e).lower()))
    return "\n".join(lines), audits, order


def ordered_comparison(query, frame, order):
    """Reindex the producer's rows by wall, elliptic endpoint and labelled mark."""
    x = SURFACES[query["target"]]
    direction = query["class"].index(1)
    (state, power), = query["insertions"]
    col = frame["basis"].index(state)
    labels = ", ".join(f"({t}, {rev}, {keep})" for t, rev, keep in order)
    rows = []
    for i, (t, rev, keep) in enumerate(order):
        h = f"fan_binding_{i}"
        rows += ["  refine congrArg₂ List.cons ?_ ?_",
                 f"  · exact EllipticCoverFan.factors_eq {x} {direction} {col} {power} {t} {rev} {keep} factors{i}",
                 f"      (by decide +kernel) rfl rfl {h}.2.1 {h}.2.2.1",
                 f"      {h}.2.2.2.1 {h}.2.2.2.2.1 {h}.2.2.2.2.2"]
    return f"""
def coverOrder : List EllipticCoverFan.Address := [{labels}]

theorem cover_permutation : coverOrder.Perm (EllipticCoverFan.addresses {x} {direction}) := by
  decide +kernel

theorem factor_order : coverOrder.map (EllipticCoverFan.factors {x} {direction} {col} {power}) =
    packetRows.map Prod.fst := by
  simp only [coverOrder, packetRows, List.map_cons, List.map_nil]
{chr(10).join(rows)}
  rfl

/-- Identify the complete submitted class before using any stabilization laws. -/
theorem canonical_inventory : recordedClass U P = EllipticCoverFan.classValue {x} {direction} {col} U P {power} :=
  EllipticCoverFan.of_inventory {x} {direction} {col} U P {power} packetRows coverOrder cover_permutation factor_order
""", ["cover_permutation", "factor_order", "canonical_inventory"]

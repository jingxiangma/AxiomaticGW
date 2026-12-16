#!/usr/bin/env python3
"""Replay a complete one-marked elliptic cover packet in Lean without Sage."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import require
from gkm_elliptic_cover_validation import VALUES, validate
from gkm_genus_two_degree_zero import query_text
from gkm_packet_descendant import verify_stage
from gkm_semisimple_action import coefficient_source
from gkm_stable_locus_factor_lean import FRAMES, literal
from gkm_stable_locus_replay import SURFACES, read
import gkm_elliptic_cover_fan as fan
import gkm_elliptic_cover_trace as trace


FACTORS = ("weight", "euler", "tangent_sum", "moving_edge", "insertion")
IMPORTS = """import AxiomaticGW.GKM.EllipticCoverInventory
import AxiomaticGW.GKM.EllipticCoverContribution
import AxiomaticGW.GKM.Fixtures.CurveReplay
import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticGW
import AxiomaticGW.GKM.Fixtures.EllipticCoverHodge
import AxiomaticGW.Surfaces.Queries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
"""


def support(query, data):
    target = query["target"]
    tables = f"CurveReplay.{FRAMES[target]}.tables"
    labels, powers = zip(*query["insertions"])
    request = query_text({**query, "labels": labels, "powers": powers})
    incidences = []
    for record in data["loci"]:
        graph = record["request"]
        vertices = literal(f"({v['genus']}, {v['image']}, {v['marks']})" for v in graph["vertices"])
        edges = literal(f"({a}, {b}, {d})" for a, b, d in graph["edges"])
        incidences.append(f"({vertices}, {edges})")
    return f"""
def request : SurfaceQuery {SURFACES[target]} := {request}
def incidences : List SingleCoverInventory.Incidence := {literal(incidences)}

theorem single_cover_support : incidences.Nodup ∧
    incidences.Perm (EllipticCoverInventory.enumerate {tables} request.beta request.insertions.length) :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem covers_fixed_graph : EllipticCoverInventory.Complete {tables}
    request.beta request.insertions.length incidences :=
  EllipticCoverInventory.covers (by decide +kernel) (by decide +kernel) (by decide +kernel)
    single_cover_support.2
"""


def coefficient_lines(packet, fields):
    rows = packet["loci"]
    values = [row[key] for row in rows for key in (*FACTORS, *fields)]
    values += [t["coefficient"] for row in rows for t in row["terms"]]
    values += [packet[key] for key in fields]
    units = [row[k]["numerator"] for row in rows for k in ("weight", "euler")]
    lines, scalar, names = coefficient_source(values, units)
    nz = ", ".join([n + "_ne" for n in names.values()] +
                   ["x_ne_zero", "y_ne_zero", "x_sub_y_ne_zero", "y_sub_x_ne_zero"])
    lines += ['local macro "elliptic_arithmetic" : tactic => `(tactic|',
              # A zero trace can normalize to a disjunction of zero factors.
              f"  ((try simp only [{nz}, or_false, false_or]) <;> (try field_simp [{nz}]) <;> (try ring_nf) <;>",
              f"    (try simp only [{', '.join(names.values())}]) <;> (try field_simp) <;> ring))"]
    return lines, scalar, nz


def coefficients(packet):
    lines, scalar, nz = coefficient_lines(packet, VALUES)
    lines += ['local macro "check_monomials" t:ident f:ident : tactic => `(tactic|',
              '  (norm_num [$t:ident, $f:ident, EllipticCoverContribution.expansion, EllipticCoverContribution.powers,',
              '    EllipticCoverContribution.scale, EllipticCoverContribution.reduceTerms,',
              '    List.sum_cons, Prod.ext_iff] <;> (repeat\' apply And.intro) <;> elliptic_arithmetic))']
    return "\n".join(lines), scalar, nz


def row_source(i, row, scalar, nz):
    terms = literal(f"({t['hodge']}, {t['flag']}, {scalar(t['coefficient'])})" for t in row["terms"])
    a, b, integral = (scalar(row[key]) for key in VALUES)
    source = f"""
def terms{i} : List Term := {terms}

theorem expansion_{i} : terms{i} = expansion factors{i} := by
  check_monomials terms{i} factors{i}

theorem reduction_{i} : reduceTerms factors{i}.retained factors{i}.power terms{i} =
    ({a}, {b}) := by
  check_monomials terms{i} factors{i}

private theorem weight_ne_{i} : factors{i}.weight ≠ 0 := by norm_num [factors{i}, {nz}]

include L in
theorem realization_{i} : contribution U P factors{i} = normal P ({a}) ({b}) := by
  exact of_expansion U P L factors{i} weight_ne_{i}
    (by norm_num [factors{i}, {nz}]) terms{i} expansion_{i} _ _ reduction_{i}

include L in
theorem integral_{i}
    (vol : I.integrate 1 (Fin 1) GenusOnePsi.stableArity (P.psi 1 (Fin 1) GenusOnePsi.stableArity 0) = 1 / 24) :
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity (contribution U P factors{i}) = {integral} := by
  rw [realization_{i} U P L]
  refine (integrate_normal P vol _ _).trans ?_
  elliptic_arithmetic
"""
    return source, [f"{key}_{i}" for key in ("expansion", "reduction", "realization", "integral")]


def assembly(packet, scalar):
    rows = range(len(packet["loci"]))
    entries = literal(f"(factors{i}, terms{i})" for i in rows)
    checks = "\n".join(f"  refine .cons ⟨⟨_, _, _, _, fan_binding_{i}⟩, expansion_{i}⟩ ?_" for i in rows)
    reductions = ", ".join(f"realization_{i} U P L" for i in rows)
    a, b, integral = (scalar(packet[key]) for key in VALUES)
    return f"""
def packetRows : List (Factors × List Term) := {entries}

/-- One checked toric factor and one complete expansion per incidence, in order. -/
theorem packet_binding : List.Forall₂
    (fun inc row ↦ (∃ t rev e m, fanMatches inc t rev e m row.1) ∧ row.2 = expansion row.1)
    incidences packetRows := by
  unfold incidences packetRows
{checks}
  exact .nil

def recordedClass : C.H 1 (Fin 1) :=
  (packetRows.map fun row ↦ contribution U P row.1).sum

include L in
theorem realize_inventory : recordedClass U P = normal P ({a}) ({b}) := by
  simp only [recordedClass, packetRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, {reductions}, normal_add]
  apply congrArg₂ (normal P) <;> elliptic_arithmetic

include L in
theorem integrate_inventory
    (vol : I.integrate 1 (Fin 1) GenusOnePsi.stableArity (P.psi 1 (Fin 1) GenusOnePsi.stableArity 0) = 1 / 24) :
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity (recordedClass U P) = {integral} := by
  rw [realize_inventory U P L]
  refine (integrate_normal P vol _ _).trans ?_
  elliptic_arithmetic
"""


def hodge_source(query, data):
    """Use the same signed smoothing flag on the actual fixed-point projector."""
    x = SURFACES[query["target"]]
    points = [row["request"]["vertices"][1]["image"] for row in data["loci"]]
    vertices = literal(f"EllipticCoverHodge.vertex {x} U P H {p} factors{i} weight_ne_{i}"
                       for i, p in enumerate(points))
    equations = ",\n    ".join(
        f"EllipticCoverHodge.vertex_eq {x} U P H {p} factors{i} weight_ne_{i} "
        f"fan_binding_{i}.2.2.1 fan_binding_{i}.2.2.2.1 hL" for i, p in enumerate(points))
    return f"""
def hodgeClass (H : HodgeCohFT.HodgeChernPolynomial C) : C.H 1 (Fin 1) :=
  {vertices}.sum

/-- The Hodge CohFT is evaluated at every elliptic vertex before stabilization. -/
theorem hodge_inventory (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      P.psi 1 _ GenusOnePsi.stableArity 0) :
    hodgeClass U P H = recordedClass U P := by
  simp only [hodgeClass, recordedClass, packetRows, List.map_cons, List.map_nil,
    {equations}]
"""


def generate(query, data, packet, inventory_digest, packet_digest):
    frame = validate(query, data, packet)
    (state, power), = query["insertions"]
    direction = query["class"].index(1)
    prefix = "AxiomaticGW.GKM.EllipticInventory_" + packet_digest[:16]
    defs, scalar, nz = coefficients(packet)
    fan_proofs, fan_names, order = fan.fan_source(query, data, packet, frame, scalar)
    names = ["single_cover_support", "covers_fixed_graph", *fan_names]
    imports = dict.fromkeys(line for block in (IMPORTS, fan.IMPORTS, trace.IMPORTS)
                            for line in block.splitlines() if line)
    lines = [*imports, "", "noncomputable section",
             "open AxiomaticGW AxiomaticGW.GKM AxiomaticGW.GKM.EquivariantCoefficients Matrix",
             "namespace " + prefix, "set_option maxHeartbeats 0", "set_option maxRecDepth 16000",
             f'def nativeRevision : String := "{data["source"]["revision"]}"',
             f'def inventorySHA256 : String := "{inventory_digest}"',
             f'def packetSHA256 : String := "{packet_digest}"',
             support(query, data), defs, fan_proofs,
             "open EllipticCoverContribution EllipticCoverStabilization",
             "variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}",
             "    (U : ForgetfulPushforward C I) (P : PsiClasses C) (L : Laws U P)"]
    for i, row in enumerate(packet["loci"]):
        proof, audits = row_source(i, row, scalar, nz)
        lines.append(proof)
        names += audits
    lines.append(assembly(packet, scalar))
    proof, audits = fan.ordered_comparison(query, frame, order)
    lines.append(proof)
    names += audits
    lines.append(hodge_source(query, data))
    names += ["packet_binding", "realize_inventory", "integrate_inventory", "hodge_inventory"]
    proof, audits = trace.comparison(query["target"], direction, frame["basis"].index(state),
                                     power, scalar, packet, order)
    lines.append(proof)
    names += audits
    lines.append("end " + prefix)
    lines += [f"#print axioms {prefix}.{name}" for name in names]
    return "\n".join(lines) + "\n", prefix, names


def replay(query_raw, inventory_raw, packet_raw, *, output=None, expected_sha256=None,
           require_comparison=False, require_bounded_packet=False):
    inventory_digest = hashlib.sha256(inventory_raw).hexdigest()
    require(expected_sha256 is None or expected_sha256 == inventory_digest, "Wrong native inventory digest")
    packet_digest = hashlib.sha256(packet_raw).hexdigest()
    query, data, packet = map(read, (query_raw, inventory_raw, packet_raw))
    source, prefix, names = generate(query, data, packet, inventory_digest, packet_digest)
    classes = ("semisimple_inventory", "descendant_class_inventory", "primitive_class_inventory")
    comparison = next((name for name in classes if name in names), None)
    require(comparison or not (require_comparison or require_bounded_packet),
            "No semisimple comparison for this class and power")
    scope = None
    if comparison:
        if "descendant_inventory" in names:
            scope = "bounded_packet"
        elif comparison == "primitive_class_inventory":
            scope = "primitive_graph"
        else:
            scope = "classical_packet_with_tails"
    require(not require_bounded_packet or scope == "bounded_packet",
            "The requested curve lies outside the certified packet window")
    with tempfile.TemporaryDirectory(prefix="gkm-elliptic-inventory-") as tmp:
        verify_stage(Path(tmp), "EllipticInventory", source, [(prefix, names)])
    if output:
        Path(output).write_text(source)
    ordinary = trace.ordinary_candidate(packet["native_integral"])
    return {"status": "kernel_checked", "namespace": prefix, "query": query,
            "native_integral": packet["native_integral"],
            "ordinary_value": [ordinary.numerator, ordinary.denominator],
            "inventory_sha256": inventory_digest, "packet_sha256": packet_digest,
            "native_count": data["native_count"], "producer_revision": data["source"]["revision"],
            "semisimple_comparison": comparison, "comparison_scope": scope,
            "theorems": names, "audited_theorems": len(names)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("query", "inventory", "packet"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--expected-sha256", help="Pin the complete native inventory")
    parser.add_argument("--require-comparison", action="store_true",
                        help="Require class equality with the semisimple graph or packet")
    parser.add_argument("--require-bounded-packet", action="store_true",
                        help="Also require agreement with the full bounded packet descendant recursion")
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        receipt = replay(args.query.read_bytes(), args.inventory.read_bytes(), args.packet.read_bytes(),
                         output=args.lean_output, expected_sha256=args.expected_sha256,
                         require_comparison=args.require_comparison,
                         require_bounded_packet=args.require_bounded_packet)
    except (ValueError, OSError, TypeError, KeyError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

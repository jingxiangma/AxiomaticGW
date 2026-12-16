#!/usr/bin/env python3
"""Check a two-marked primitive elliptic cover packet offline in Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import require
from export_admcycles_certificate import rational_text
from export_gkm_certificate import polynomial_text
from gkm_elliptic_cover_fan import fan_tactics, toric_facts
from gkm_elliptic_cover_replay import coefficient_lines, support
from gkm_elliptic_cover_trace import ordinary_candidate
from gkm_elliptic_pair_validation import VALUES, _moment, validate
from gkm_packet_descendant import verify_stage
from gkm_research_query import regular_presentation
from gkm_stable_locus_factor_lean import FRAMES, literal
from gkm_stable_locus_replay import SURFACES, read


IMPORTS = """import AxiomaticGW.GKM.Fixtures.EllipticPairPacket
import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails
import AxiomaticGW.GKM.Fixtures.EllipticPairGW
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open AxiomaticGW AxiomaticGW.GKM AxiomaticGW.GKM.EquivariantCoefficients
open EllipticPairCover EllipticPairFan EllipticPairStabilization
open EllipticCoverContribution (Term)
open BlowupQuantumIdempotents (Index)
open scoped Matrix
open SmallQuantumGeneratorComparison (generator state)
"""


# The normalization may close all goals (e.g. zero insertions) or leave
# several nontrivial rational identities, one per coefficient.
CHECKS = """local macro "pair_check" t:tactic : tactic =>
  `(tactic| ($t:tactic <;> (repeat' apply And.intro) <;> elliptic_arithmetic))

local macro "pair_expansion" t:ident f:ident h:ident : tactic =>
  `(tactic| (rw [expansion, $h:ident] <;>
    pair_check (norm_num [$t:ident, scale, hodge, $f:ident, Prod.ext_iff])))
"""


def row_source(i, address, factors, marks, a, b, args, row, scalar, facts):
    """Replay the ordered expansion and integrate it against the proved moment table."""
    terms = literal(f"({t['hodge']}, {t['flag']}, {scalar(t['coefficient'])})" for t in row["terms"])
    powers = literal(f"({t['hodge']}, {t['flag']})" for t in row["terms"])
    retained = [n for n, mark in zip((a, b), row["marked_vertices"]) if mark]
    moments = []
    for term in row["terms"]:
        h, k = term["hodge"], term["flag"]
        value = _moment([*retained, k], h)
        moments.append(f"show multiplicity {marks} {a} {b} {h} {k} = {value} by decide +kernel")
    rules = ",\n    ".join([f"factors{i}", f"terms{i}", *moments])
    return f"""
def factors{i} : Factors := ⟨{marks}, {a}, {b}, {', '.join(factors)}⟩
def terms{i} : List Term := {terms}

theorem fan_binding_{i} : factors {args} {address} = factors{i} :=
  factors_eq {args} {address} factors{i} (by decide +kernel) rfl rfl rfl
    {' '.join(facts)}

theorem expansion_{i} : terms{i} = expansion factors{i} := by
  have hp : profiles factors{i} = {powers} := by decide +kernel
  pair_expansion terms{i} factors{i} hp

theorem binding_{i} : row {args} {address} = (factors{i}, terms{i}) := by
  rw [row, fan_binding_{i}, expansion_{i}]

theorem integral_{i} : rowIntegral (factors{i}, terms{i}) = {scalar(row['native_integral'])} := by
  pair_check (norm_num [rowIntegral, evaluate, smul_eq_mul, List.sum_cons,
    {rules}])
"""


def assembly(x, d, j, l, a, b, addresses, packet, scalar):
    args = f"{x} {d} {j} {l} {a} {b}"
    rows = range(len(addresses))
    entries = literal(f"(factors{i}, terms{i})" for i in rows)
    bindings = ", ".join(f"binding_{i}" for i in rows)
    integrals = ", ".join(f"integral_{i}" for i in rows)
    integral = packet["native_integral"]
    # Keep the submitted fraction in the claim. Only the specialization witness may cancel.
    witness = regular_presentation(integral)
    numerator = polynomial_text(witness["numerator"], ring=True)
    denominator = polynomial_text(witness["denominator"], ring=True)
    limit = rational_text(ordinary_candidate(integral))
    return f"""
def coverOrder : List Address := {literal(addresses)}
def packetRows : List Row := {entries}

/-- The requested curve, states and exponents are bound in their original order. -/
theorem labelled_request : request = ⟨1, generator {x} {d},
    [⟨state {x} {j}, {a}⟩, ⟨state {x} {l}, {b}⟩]⟩ := by decide +kernel

theorem incidence_order : coverOrder.map (incidence {x}) = incidences := by decide +kernel

theorem cover_permutation : coverOrder.Perm (addresses {x} {d}) := by decide +kernel

theorem packet_binding : coverOrder.map (row {args}) = packetRows := by
  simp only [coverOrder, packetRows, List.map_cons, List.map_nil, {bindings}]

theorem integral_sum : (packetRows.map rowIntegral).sum = {scalar(integral)} := by
  pair_check (simp only [packetRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, {integrals}])

/-- The full rational function has a regular presentation at the origin.
No individual fixed locus is specialized. -/
theorem ordinary_native : Specializes ({scalar(integral)} : Coefficient) ({limit}) ∧
    SurfaceGenusOne.queryValue? request = some ({limit}) := by
  refine ⟨⟨({numerator}), ({denominator}), ?_, ?_, ?_⟩, by decide +kernel⟩
  · norm_num [atZero]
  · pair_check (norm_num [embed_C, embed_X_zero, embed_X_one])
  · norm_num [atZero]

variable {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (L : EllipticPairVolumes.Geometry U F N P)

def recordedClass : C.H 1 (Fin 2) := (packetRows.map (rowClass U F N P)).sum

theorem canonical_inventory : recordedClass U F N P =
    ((addresses {x} {d}).map (fun z ↦ rowClass U F N P (row {args} z))).sum :=
  of_inventory {args} (rowClass U F N P) coverOrder packetRows cover_permutation packet_binding

include L in
theorem hodge_inventory (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 = P.psi 1 _ GenusOnePsi.stableArity 0) :
    recordedClass U F N P = EllipticPairHodge.classValue {x} U F P H {d} {j} {l} {a} {b} := by
  rw [canonical_inventory U F N P]
  exact EllipticPairHodge.class_eq {x} U F N P H L hL {d} {j} {l} {a} {b}

include L in
theorem calibrated_inventory (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 = P.psi 1 _ GenusOnePsi.stableArity 0) :
    recordedClass U F N P = EllipticPairIteration.calibrated P
      (EllipticPairHodge.classValue {x} U F P H {d} {j} {l} 0 0)
      (EllipticPairHodge.firstTail {x} H {d} {j} {l})
      (EllipticPairHodge.secondTail {x} H {d} {j} {l}) {a} {b} := by
  rw [hodge_inventory U F N P L H hL]
  exact EllipticPairHodge.descendant {x} U F N P H L {d} {j} {l} {a} {b}

include L in
theorem integrate_inventory :
    I.integrate 1 (Fin 2) stable (recordedClass U F N P) = {scalar(integral)} := by
  rw [recordedClass, integrate_rows U F N P L, integral_sum]

include L in
theorem ordinary_inventory :
    Specializes (I.integrate 1 (Fin 2) stable (recordedClass U F N P)) ({limit}) ∧
    SurfaceGenusOne.queryValue? request = some ({limit}) := by
  rw [integrate_inventory U F N P L]
  exact ordinary_native

include L in
/-- Equivariant stable-map meaning under the geometric comparisons for the
primary fan, the classical theory and the requested two-point columns. -/
theorem geometric_inventory (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 = P.psi 1 _ GenusOnePsi.stableArity 0)
    {{Ω : GromovWittenTheory Coefficient (Index {x} → Coefficient)
      (SurfaceTarget.Curve {x}) (SurfaceTarget.effective {x}) C}}
    {{M : StableMapDescendants Ω}} {{V : UnstableDescendantConventions M I}}
    {{G : StableMapIntersection V}} {{T : StableMapStabilization G}}
    (K : RationalTailIntersection G T P)
    (hprimary : Ω.omega 1 (Fin 2) stable (generator {x} {d}) ![Pi.single {j} 1, Pi.single {l} 1] =
      EllipticPairHodge.classValue {x} U F P H {d} {j} {l} 0 0)
    (hzero : ∀ u v, Ω.omega 1 (Fin 2) stable 0 ![u, v] =
      (SurfaceHodgeCohFT.theory {x} H).omega 1 (Fin 2) stable
        ![(EquivariantCalibrationReplay.request {x}).restrictions *ᵥ u,
          (EquivariantCalibrationReplay.request {x}).restrictions *ᵥ v])
    (hmetric : ∀ i u, Ω.pairing.form (Pi.single i 1) u =
      ((EquivariantCalibrationReplay.tables {x}).metric *ᵥ u) i)
    (hleft : ∀ k < {a}, ∀ i, V.invariant 0 (Fin 2) (generator {x} {d}) ![0, k]
      ![Pi.single i 1, Pi.single {j} 1] = PrimitiveEllipticAllPowers.toric {x} {d} k i {j})
    (hright : ∀ k < {b}, ∀ i, V.invariant 0 (Fin 2) (generator {x} {d}) ![0, k]
      ![Pi.single i 1, Pi.single {l} 1] = PrimitiveEllipticAllPowers.toric {x} {d} k i {l}) :
    M.invariant I 1 (Fin 2) stable (generator {x} {d}) ![{a}, {b}]
      ![Pi.single {j} 1, Pi.single {l} 1] = {scalar(integral)} := by
  rw [EllipticPairHodge.geometric {x} U F N P H L {d} {j} {l} {a} {b}
    K hprimary hzero hmetric hleft hright, ← hodge_inventory U F N P L H hL]
  exact integrate_inventory U F N P L
"""


def packet_comparison(x, d, j, l, a, b, integral):
    """Require a dimension-sufficient certified action. The ruling is outside the first window."""
    eff = f"(SurfaceTarget.effective {x})"
    series = f"NovikovSeries {eff} Coefficient"
    beta = f"(generator {x} {d})"
    if (x, d) == (".hirzebruchOne", 1):
        cal = "cal"
        columns = f"""
    (cal : ℕ → SurfaceTarget.Curve {x} → Module.End Coefficient (Index {x} → Coefficient))
    (hleft : ∀ k < {a}, {a} - 1 - k + {b} ≤ 2 →
      cal (k+1) {beta} (Pi.single {j} 1) = PrimitiveEllipticAllPowers.column {x} {d} k {j})
    (hright : ∀ k < {b}, {a} + ({b} - 1 - k) ≤ 2 →
      cal (k+1) {beta} (Pi.single {l} 1) = PrimitiveEllipticAllPowers.column {x} {d} k {l})"""
        proofs = "hleft hright"
    else:
        cal = f"(PrimitivePacketTails.calibration {x})"
        columns = ""
        proofs = "\n    ".join(f"(fun k _ _ ↦ PrimitivePacketTails.calibration_column {x} k ⟨{d}, by decide⟩ {i})"
                               for i in (j, l))
    primary = f"""
    (hprimary : EllipticPairHodge.packetClass {x} frame jet Z {beta} hβ
      ![Pi.single {j} 1, Pi.single {l} 1] =
      EllipticPairHodge.classValue {x} U F P H {d} {j} {l} 0 0)""" if a + b <= 2 else ""
    classical = f"""
    (hzero : ∀ i : Fin 2 → Index {x},
      EllipticPairHodge.packetClass {x} frame jet Z 0 h0 (fun s ↦ Pi.single (i s) 1) =
      (SurfaceHodgeCohFT.theory {x} H).omega 1 _ stable
        (fun s ↦ (EquivariantCalibrationReplay.request {x}).restrictions.col (i s)))""" if a + b else ""
    hp = "(fun _ ↦ hprimary)" if primary else "(by intro h; omega)"
    hz = "(fun _ ↦ hzero)" if classical else "(by intro h; omega)"
    return f"""
include L in
/-- The graph packet computes the same integral under finite class comparisons.
The frame and jet supply the metric, flat unit, loop and translation certificates. -/
theorem packet_inventory (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 = P.psi 1 _ GenusOnePsi.stableArity 0)
    {{E n : ℕ}} {{g h u : Index {x} → {series}}}
    {{f r η : Matrix (Index {x}) (Index {x}) ({series})}}
    {{R : ℕ → Matrix (Index {x}) (Index {x}) ({series})}} {{T : ℕ → Index {x} → {series}}}
    (frame : GiventalNovikovFrame.Certified {eff} E g f r η u)
    (jet : GiventalNovikovJet.Certified {eff} E n g h R T)
    (Z : StrataRealization C 1 (Fin 2)) (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (h0 : 0 ∈ {eff}.bounded E) (hβ : {beta} ∈ {eff}.bounded E){columns}{primary}{classical} :
    PacketDescendant.descendant frame jet stable Z P I {cal} hd {beta} hβ
      ![{a}, {b}] ![Pi.single {j} 1, Pi.single {l} 1] = {integral} := by
  rw [EllipticPairHodge.packet {x} U F N P H L {d} {j} {l} {a} {b} frame jet Z h0 hd hβ
    {cal} {hp} {hz}
    {proofs}, ← hodge_inventory U F N P L H hL]
  exact integrate_inventory U F N P L
"""


def generate(query, data, packet, inventory_digest, packet_digest):
    frame = validate(query, data, packet)
    target = query["target"]
    x, d = SURFACES[target], query["class"].index(1)
    (left, a), (right, b) = query["insertions"]
    j, l = (frame["basis"].index(label) for label in (left, right))
    args = f"{x} {d} {j} {l} {a} {b}"
    prefix = "AxiomaticGW.GKM.EllipticPairInventory_" + packet_digest[:16]
    coeffs, scalar, _ = coefficient_lines(packet, VALUES)
    lines = [IMPORTS, "namespace " + prefix, "set_option maxHeartbeats 0", "set_option maxRecDepth 16000",
             f'def nativeRevision : String := "{data["source"]["revision"]}"',
             f'def inventorySHA256 : String := "{inventory_digest}"',
             f'def packetSHA256 : String := "{packet_digest}"',
             support(query, data), *coeffs, CHECKS, fan_tactics(f"SurfaceFrames.{FRAMES[target]}.request")]
    proofs, order = {}, []
    audits = ["single_cover_support", "covers_fixed_graph"]

    def prove(claim, proof):
        if claim not in proofs:
            name = f"toric_fact_{len(proofs)}"
            proofs[claim] = name
            lines.extend([f"private theorem {name} : {claim} := by", *proof, ""])
        return proofs[claim]

    for i, (record, row) in enumerate(zip(data["loci"], packet["loci"])):
        t, rev, factors, facts = toric_facts(query, record, row, frame, scalar, prove)
        marks = "(" + ", ".join(str(m == 1).lower() for m in row["marked_vertices"]) + ")"
        address = f"({t}, {str(rev).lower()}, {marks})"
        order.append(address)
        lines.append(row_source(i, address, factors, marks, a, b, args, row, scalar, facts))
        audits += [f"{kind}_{i}" for kind in ("fan_binding", "expansion", "binding", "integral")]
    lines.append(assembly(x, d, j, l, a, b, order, packet, scalar))
    lines.append(packet_comparison(x, d, j, l, a, b, scalar(packet["native_integral"])))
    audits += ["labelled_request", "incidence_order", "cover_permutation", "packet_binding", "integral_sum",
               "ordinary_native", "canonical_inventory", "hodge_inventory", "calibrated_inventory",
               "integrate_inventory", "ordinary_inventory", "geometric_inventory", "packet_inventory"]
    lines.append("end " + prefix)
    lines += [f"#print axioms {prefix}.{name}" for name in audits]
    return "\n".join(lines) + "\n", prefix, audits


def replay(query_raw, inventory_raw, packet_raw, *, output=None, expected_sha256=None,
           expected_packet_sha256=None):
    inventory_digest = hashlib.sha256(inventory_raw).hexdigest()
    require(expected_sha256 is None or expected_sha256 == inventory_digest, "Wrong native inventory digest")
    packet_digest = hashlib.sha256(packet_raw).hexdigest()
    require(expected_packet_sha256 is None or expected_packet_sha256 == packet_digest, "Wrong class packet digest")
    query, data, packet = map(read, (query_raw, inventory_raw, packet_raw))
    source, prefix, names = generate(query, data, packet, inventory_digest, packet_digest)
    with tempfile.TemporaryDirectory(prefix="gkm-elliptic-pair-") as tmp:
        verify_stage(Path(tmp), "EllipticPair", source, [(prefix, names)])
    if output:
        Path(output).write_text(source)
    value = ordinary_candidate(packet["native_integral"])
    return {"status": "kernel_checked", "namespace": prefix, "query": query,
            "inventory_sha256": inventory_digest, "packet_sha256": packet_digest,
            "producer_revision": data["source"]["revision"], "native_count": data["native_count"],
            "native_integral": packet["native_integral"], "ordinary_value": [value.numerator, value.denominator],
            "theorems": names, "audited_theorems": len(names)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("query", "inventory", "packet"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--expected-sha256", help="Pin the complete native inventory")
    parser.add_argument("--expected-packet-sha256", help="Pin the complete class packet")
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        receipt = replay(args.query.read_bytes(), args.inventory.read_bytes(), args.packet.read_bytes(),
                         output=args.lean_output, expected_sha256=args.expected_sha256,
                         expected_packet_sha256=args.expected_packet_sha256)
    except (ValueError, OSError, TypeError, KeyError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

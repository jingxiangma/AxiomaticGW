#!/usr/bin/env python3
"""Certify a labelled genus-one handle integral one degree below the top.

The certificate reduces the integrated packet restriction to its exact divisor
weights times genus-zero factorials. With --native it also proves that the
selected pullback agrees with the archived primitive GKM jet.
"""
import argparse
import json
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import sys
import tempfile

import check_gkm_inputs as codec
import gkm_novikov_action as nov
import gkm_semisimple_action as jet
from gkm_packet_descendant import packet_proof, verify_stage
from gw_query import LABELS, natural


IMPORTS = ("import AxiomaticGW.GKM.SurfacePacketEllipticPairing\n"
           "import AxiomaticGW.GKM.GiventalTestPrecision\n"
           "import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison\n")
AUDITED = ("request_binding", "insertion_binding", "stable", "retained", "test_degree", "factorial_pairing")


def select(query, frame):
    fields = {"target", "class", "insertions", "node_psi"}
    codec.require(isinstance(query, dict) and set(query) == fields, "Expected a labelled elliptic handle request")
    codec.require(query["target"] == frame["target"], "Request and calibration targets differ")
    codec.require(frame["order"] >= 1, "The divisor sector requires a positive loop order")
    beta = query["class"]
    codec.require(isinstance(beta, list) and len(beta) == len(frame["curve_generators"]),
                  "Expected a full effective curve vector")
    beta = [natural(x) for x in beta]
    codec.require(beta in frame["classes"], "Curve lies outside the retained energy window")
    rows = query["insertions"]
    codec.require(isinstance(rows, list) and all(isinstance(row, list) and len(row) == 2
                  and isinstance(row[0], str) and row[0] in LABELS and row[0] in frame["surface_basis"]
                  for row in rows), "Expected ordered [surface basis state, old cotangent power] pairs")
    old = [natural(row[1]) for row in rows]
    flags = query["node_psi"]
    codec.require(isinstance(flags, list) and len(flags) == 2, "Expected two ordered node powers")
    first, second = map(natural, flags)
    codec.require(len(rows) >= 2 and sum(old) + first + second == len(rows) - 2,
                  "The test degree must be exactly one below the rational normalization dimension")
    return frame["classes"].index(beta), [frame["surface_basis"].index(row[0]) for row in rows], old


def rational_psi_integral(powers):
    """Genus-zero labelled cotangents with the stability and degree checks."""
    dimension = len(powers) - 3
    if dimension < 0 or sum(powers) != dimension:
        return 0
    return factorial(dimension) // prod(factorial(k) for k in powers)


def normalization_factors(old, node):
    """Factorial integrals on each rational component, in original marking order."""
    all_powers = [*node, *old]
    psi = [rational_psi_integral([*node, *(k + int(i == label) for i, k in enumerate(old))])
           for label in range(len(old))]
    tails = []
    for size in range(2, len(old) + 1):
        for subset in combinations(range(len(old)), size):
            main = rational_psi_integral([0, *node, *(k for i, k in enumerate(old) if i not in subset)])
            tail = rational_psi_integral([0, *(old[i] for i in subset)])
            tails.append({"old_marks": list(subset), "factor": main * tail})
    return {"kappa": rational_psi_integral([2, *all_powers]), "psi": psi, "loop": 0, "tails": tails}


def factor_table_source(table):
    psi = jet.vector(list(map(str, table["psi"])))
    # The default covers every tail with zero integral. Lean checks all subsets.
    terms = [f"if marks.val = ({{{', '.join(map(str, row['old_marks']))}}} : Finset Marks) "
             f"then {row['factor']} else " for row in table["tails"] if row["factor"]]
    return ["def factorTable : EllipticDivisorIndex Marks → ℚ",
            f"  | .kappa => {table['kappa']}", f"  | .psi j => ({psi} : Marks → ℚ) j", "  | .loop => 0",
            "  | .tail marks => " + "".join(terms) + "0",
            "theorem normalization_factors : ∀ i : EllipticDivisorIndex Marks,",
            "    i.presentation.psiPairing powers = factorTable i := by decide +kernel", ""]


def query_source(prefix, query, frame, selected, native, table=None):
    row, indices, old = selected
    n = len(old)
    first, second = query["node_psi"]
    rank = frame["state_rank"]
    ns = prefix + ".EllipticHandle_" + jet.sha(json.dumps(query, sort_keys=True, separators=(",", ":")).encode())[:16]
    def vector(xs):
        return jet.vector([str(x) for x in xs])
    literal = "[" + ", ".join(f"⟨{LABELS[name]}, {power}⟩" for name, power in query["insertions"]) + "]"
    audits = AUDITED + (("native_tested_class",) if native else ())
    lines = ["", f"namespace {ns}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients",
             "open GiventalEllipticDivisorShapes GiventalDivisorStrata", "noncomputable section",
             f"abbrev Marks := Fin {n}", "abbrev Cut := Option (Option Marks)",
             f"def request : SurfaceQuery X := ⟨1, {vector(query['class'])}, {literal}⟩",
             f"def curve : X.Curve := b{row}", f"def stateIndex : Marks → Fin {rank} := {vector(indices)}",
             f"def oldPowers : Marks → ℕ := {vector(old)}",
             f"def powers : Cut → ℕ := Option.elim' {first} (Option.elim' {second} oldPowers)",
             f"def insertions (j : Marks) : Fin {rank} → Series := Pi.single (stateIndex j) 1",
             f"theorem request_binding : X = SurfaceTarget{nov.SURFACES[query['target']]} ∧",
             "    request = ⟨1, curve, List.ofFn (fun j : Marks ↦",
             "      ⟨SmallQuantumGeneratorComparison.state X (stateIndex j), powers (some (some j))⟩)⟩ ∧",
             f"    powers none = {first} ∧ powers (some none) = {second} := by decide +kernel",
             "theorem insertion_binding (j : Marks) : insertions j = Pi.single (stateIndex j) 1 := rfl",
             "theorem stable : StableArity 1 Marks := by norm_num only [StableArity, Marks, Fintype.card_fin]",
             f"theorem retained : curve ∈ D.bounded {frame['energy_bound']} := by rw [← X.bounded_eq]; decide +kernel",
             "theorem test_degree : (∑ j, powers j) + 1 = StableArity.dimension 0 Cut := by decide +kernel",
             "variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}",
             "    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)",
             "    (N : NonseparatingPushforward C I) (psi : PsiClasses C)",
             "    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)",
             "    (geom : HandleDivisorRealization U F N psi Z stable)",
             "include geom in",
             "theorem factorial_pairing (volume : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1) :",
             "    let r := StableArity.double_option_iff.mpr stable",
             "    I.integrate 0 Cut r (C.nonseparating 0 Marks stable",
             "      (frameCertified.surfaceClass certified curve retained 1 (Z 1 Marks) insertions) *",
             "      psi.monomial 0 Cut r powers) = ∑ i : EllipticDivisorIndex Marks,",
             "        i.presentation.movingWeight norm inverseNorm P (R 1) (T 2) curve insertions *",
             "          algebraMap ℚ Coefficient (i.presentation.psiPairing powers) :=",
             "  frameCertified.surface_elliptic_handle_factorials certified curve retained (by decide)",
             "    U F N psi Z stable geom volume insertions powers test_degree", ""]
    if native:
        lines.extend([
            "/-- Both jets give the same class on the ordered normalization after the requested test. -/",
            "theorem native_tested_class :",
            "    let z := psi.monomial 0 Cut (StableArity.double_option_iff.mpr stable) powers",
            "    C.nonseparating 0 Marks stable (frameCertified.surfaceClass certified curve retained 1",
            "      (Z 1 Marks) insertions) * z = C.nonseparating 0 Marks stable",
            "      ((PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.certified X)",
            "        curve retained 1 (Z 1 Marks) insertions) * z :=",
            "  GiventalNovikovRestriction.handle_monomial_agree (le_refl (PrimitiveNovikovWindow.bound X))",
            "    frameCertified (PrimitiveNovikovWindow.frame X) certified (PrimitiveNovikovWindow.certified X)",
            "    curve retained (le_refl 1) (le_refl 1) native_norm native_inverseNorm native_loop native_translation",
            "    native_forward insertions insertions (fun _ _ _ _ ↦ rfl) stable (Z 1 Marks) psi powers test_degree.ge", ""])
    if table is not None:
        lines.extend(factor_table_source(table))
        lines.extend([
            "include geom in",
            "theorem expanded_pairing (volume : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1) :",
            "    let r := StableArity.double_option_iff.mpr stable",
            "    I.integrate 0 Cut r (C.nonseparating 0 Marks stable",
            "      (frameCertified.surfaceClass certified curve retained 1 (Z 1 Marks) insertions) *",
            "      psi.monomial 0 Cut r powers) = ∑ i : EllipticDivisorIndex Marks,",
            "        i.presentation.movingWeight norm inverseNorm P (R 1) (T 2) curve insertions *",
            "          algebraMap ℚ Coefficient (factorTable i) := by",
            "  simpa only [normalization_factors] using factorial_pairing U F N psi Z geom volume", ""])
        audits += ("normalization_factors", "expanded_pairing")
    lines += [f"#print axioms {ns}.{name}" for name in audits]
    lines.extend(["end", f"end {ns}", ""])
    return "\n".join(lines), ns, audits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--calibration", required=True, type=Path)
    parser.add_argument("--certificate", required=True, type=Path)
    parser.add_argument("--native", action="store_true", help="Verify the pinned first-positive native calibration")
    parser.add_argument("--expand-factors", action="store_true",
                        help="Enumerate the labelled rational tails and certify each genus-zero integer factor")
    args = parser.parse_args()
    codec.require(args.certificate.suffix == ".lean", "Certificate output must be a .lean file")
    raw, packet_bytes, held = (p.read_bytes() for p in (args.request, args.packet, args.calibration))
    query, frame = jet.decode(raw), jet.decode(held)["request"]
    selected = select(query, frame)
    packet = nov.check(packet_bytes, query["target"], frame["order"], frame["energy_bound"], held)
    source, prefix, _, stages, _ = packet_proof(query["target"], packet_bytes, packet, held, frame,
                                                    native=args.native)
    table = normalization_factors(selected[2], query["node_psi"]) if args.expand_factors else None
    claim, ns, names = query_source(prefix, query, frame, selected, args.native, table)
    packet_audits = [audit for _, _, stage_audits in stages for audit in stage_audits]
    if not packet_audits:
        packet_audits = [(prefix, nov.audited_theorems(frame["order"]))]
    certificate = IMPORTS + source + claim
    with tempfile.TemporaryDirectory(prefix="gw-elliptic-handle-") as scratch:
        verify_stage(Path(scratch), "Handle", certificate, [*packet_audits, (ns, names)])
    args.certificate.write_text(certificate, encoding="utf-8")
    print(json.dumps({"request": query, "request_sha256": jet.sha(raw), "packet_sha256": jet.sha(packet_bytes),
                      "calibration_sha256": jet.sha(held), "certificate_sha256": jet.sha(certificate.encode()),
                      "audited_theorems": sum(len(group) for _, group in packet_audits) + len(names),
                      "normalization_dimension": len(query["insertions"]) - 1,
                      **({"factor_table": table} if table is not None else {}),
                      **{name: ns + "." + name for name in names}}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)

#!/usr/bin/env python3
"""Certify the cycle contribution to an ambient cotangent test of an ordered handle.

The ordered insertions give the powers at old markings. A genus-one request may also
name the two node powers and a branch to expand into separating divisors.
The certificate compares finite packet classes at the submitted loop order.
"""
import argparse
import json
import sys
import tempfile
from pathlib import Path
from itertools import combinations

import check_gkm_inputs as codec
import gkm_novikov_action as nov
import gkm_semisimple_action as jet
from gkm_packet_descendant import packet_proof, select, verify_stage
from gkm_packet_elliptic_handle import rational_psi_integral
from gw_query import LABELS, natural

IMPORTS = """import AxiomaticGW.GKM.SurfacePacketCycleCut
import AxiomaticGW.GKM.GiventalTestPrecision
import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison
"""


def handle_request(query, frame):
    if isinstance(query, dict) and ("node_psi" in query or "expand_branch" in query or "original_loop_psi" in query):
        base = {key: value for key, value in query.items() if key not in ("node_psi", "expand_branch", "original_loop_psi")}
        selected = select(base, frame, require_full_order=False)
        codec.require(query["genus"] == 1, "Branch divisors require an elliptic handle")
        flags = query.get("node_psi")
        codec.require(isinstance(flags, list) and len(flags) == 2, "Expected ordered plus and minus powers")
        plus, minus = map(natural, flags)
        if "expand_branch" in query or "original_loop_psi" not in query:
            branch = query.get("expand_branch")
            codec.require(branch in ("plus", "minus"), "Choose plus or minus in expand_branch")
            codec.require((plus if branch == "plus" else minus) > 0, "The expanded branch must have positive power")
        if "original_loop_psi" in query:
            codec.require(query["original_loop_psi"] in ("plus", "minus"), "Choose an original loop flag")
            codec.require(frame["order"] >= 2, "An original powered loop needs order two")
        return selected
    selected = select(query, frame, require_full_order=False)
    codec.require(query["genus"] > 0, "An ordered handle requires positive ambient genus")
    return selected


def internal_loop_pairing(old, plus, minus):
    """Pair the shared-edge square and every labelled transverse split with this test."""
    if sum(old) + plus + minus + 2 != len(old) - 1:
        return 0
    value = -(rational_psi_integral([*old, plus + 2, minus]) +
              2 * rational_psi_integral([*old, plus + 1, minus + 1]) +
              rational_psi_integral([*old, plus, minus + 2]))
    for size in range(1, len(old)):
        for side in combinations(range(len(old)), size):
            left = [plus, *(old[i] for i in side)]
            right = [minus, *(k for i, k in enumerate(old) if i not in side)]
            value += (rational_psi_integral([*left, 1]) * rational_psi_integral([*right, 0]) +
                      rational_psi_integral([*left, 0]) * rational_psi_integral([*right, 1]))
    return value


def original_loop_claim(query, names, lines):
    """Isolate the powered source loop in the formal boundary packet and evaluate its test factor."""
    old = [power for _, power in query["insertions"]]
    n = len(old) - 1
    orientation = int(query["original_loop_psi"] == "minus")
    factor = internal_loop_pairing(old, *query["node_psi"])
    names.extend(["original_flag_binding", "original_loop_factor", "original_loop_packet"])
    lines.extend(["open GiventalEllipticNodeExcess GiventalHandleDecoratedLoop GiventalNodeFactorization",
                  "open GiventalRefinementHandleRealization GiventalRefinementPacket GiventalBoundaryType",
                  f"def originalFlag : Fin 2 := {orientation}",
                  f"theorem original_flag_binding : originalFlag = {orientation} := rfl",
                  f"theorem original_loop_factor : pairing {n} labels testPowers = ({factor} : ℚ) := by decide +kernel",
                  "open Classical in",
                  "theorem original_loop_packet (F : SeparatingPushforward C I)",
                  "    (V : ∀ j M, [Fintype M] → StrataRealization C j M)",
                  "    (hp : (V 0 Cut).LegPsiCompatible psi (StableArity.double_option_iff.mpr stable))",
                  "    (h₁ : (V 0 Cut).map (StrataModule.basis (TautologicalStratum.fundamental 0 Cut",
                  "       (StableArity.double_option_iff.mpr stable))) = 1)",
                  f"    (hc : ∀ i, (labelled {n} labels i).expression.Compatible V F N)",
                  f"    (hd : ∀ i, (labelled {n} labels i).expression.CotangentCompatible V psi)",
                  "    (G : PointTarget.GenusZeroPsiFormula psi I) :",
                  "    let sn := StableArity.double_option_iff.mpr stable",
                  "    let x := TautologicalStratum.mk (source stable originalFlag) (loop sn).graph_totalGenus",
                  "    let B := OrderedBoundary.handle stable",
                  "    let L := realize (V 0 Cut)",
                  "    let z := psi.monomial 0 Cut sn testPowers",
                  "    let inputs := frameCertified.surfaceBoundaryInputs certified curve retained 1",
                  "      (StableArity.dimension 0 Cut) insertions",
                  "    let weight := fun y : TautologicalStratum 1 Marks ↦",
                  "      frameCertified.surfaceTermWeight certified curve retained y insertions",
                  "    I.integrate 0 Cut sn (L (frameCertified.surfaceBoundaryCurve certified curve retained",
                  "      1 insertions B) * z) =",
                  f"      (if x ∈ inputs then weight x * algebraMap ℚ Coefficient ({factor} : ℚ) else 0) +",
                  "        ∑ y ∈ inputs.erase x, weight y * I.integrate 0 Cut sn (L (extend Coefficient",
                  "          (rawBasis y B)) * z) := by",
                  "  simpa only [original_loop_factor] using frameCertified.surface_elliptic_node_packet_pairing",
                  "    certified curve retained stable insertions F N psi V hp h₁ originalFlag",
                  f"    {n} labels hc hd G testPowers"])


def exterior_branch_claim(query, names, lines):
    """Peel a specified positive power and express its integral on the component spaces."""
    plus, minus = query["node_psi"]
    expand_plus = query["expand_branch"] == "plus"
    flag = str(expand_plus).lower()
    remaining_plus, remaining_minus = plus - int(expand_plus), minus - int(not expand_plus)
    n = len(query["insertions"]) - 1
    names.extend(["branch_binding", "anchor_binding", "channel_count", "branch_reduction"])
    lines.extend(["open GiventalGraphNode GiventalEllipticSelfPullback GiventalEllipticNodeCotangent",
                  f"def labels : Old {n} ≃ Marks := ExtraMarkings.finEquiv {n} 1",
                  f"def selectedBranch : Bool := {flag}",
                  f"def testPowers : Cut → ℕ := nodeInputs powers {plus} {minus}",
                  f"def remainingPowers : Cut → ℕ := nodeInputs powers {remaining_plus} {remaining_minus}",
                  f"theorem branch_binding : selectedBranch = {flag} ∧",
                  f"    testPowers none = {plus} ∧ testPowers (some none) = {minus} ∧",
                  "    (∀ j : Marks, testPowers (some (some j)) = powers j) ∧",
                  f"    remainingPowers = nodeInputs powers {remaining_plus} {remaining_minus} := by decide +kernel",
                  f"theorem anchor_binding : labels (ExtraMarkings.oldLabel {n} (0 : Fin 1)) = 0 := by decide +kernel",
                  f"theorem channel_count : (branchDivisors {n} selectedBranch).card = {2**n - 1} := by",
                  f"  have h := card_branchDivisors {n} selectedBranch",
                  "  omega",
                  "theorem branch_reduction (F : SeparatingPushforward C I) (B : GluingForgetfulCompatibility F N)",
                  "    (Kψ : PsiForgetFormula psi) (tails : PsiBoundaryExpansion.TailCompatible Kψ F N) :",
                  "    let sn := StableArity.double_option_iff.mpr stable",
                  "    let value := C.nonseparating 0 Marks stable (frameCertified.surfaceClass certified curve retained",
                  "      1 Z insertions)",
                  "    I.integrate 0 Cut sn (value * psi.monomial 0 Cut sn testPowers) =",
                  f"      ∑ i ∈ branchDivisors {n} selectedBranch, componentIntegral I (labelled {n} labels i)",
                  "        (value * psi.monomial 0 Cut sn remainingPowers) := by",
                  "  dsimp only",
                  "  have split : psi.monomial 0 Cut (StableArity.double_option_iff.mpr stable) testPowers =",
                  "      psi.psi 0 Cut (StableArity.double_option_iff.mpr stable)",
                  "        (if selectedBranch then none else some none) *",
                  "      psi.monomial 0 Cut (StableArity.double_option_iff.mpr stable) remainingPowers :=",
                  f"    monomial_branch psi stable selectedBranch {remaining_plus} {remaining_minus} powers",
                  "  rw [split]",
                  "  exact frameCertified.surface_elliptic_handle_branch_test certified curve retained stable B psi",
                  f"    Kψ tails {n} labels selectedBranch Z insertions _"])


def node_claim(query, names, ns, lines):
    if "expand_branch" in query:
        exterior_branch_claim(query, names, lines)
    else:
        plus, minus = query["node_psi"]
        n = len(query["insertions"]) - 1
        names.append("test_binding")
        lines.extend(["open GiventalGraphNode GiventalEllipticSelfPullback",
                      f"def labels : Old {n} ≃ Marks := ExtraMarkings.finEquiv {n} 1",
                      f"def testPowers : Cut → ℕ := nodeInputs powers {plus} {minus}",
                      f"theorem test_binding : testPowers none = {plus} ∧ testPowers (some none) = {minus} ∧",
                      "    ∀ j : Marks, testPowers (some (some j)) = powers j := by decide +kernel"])
    if "original_loop_psi" in query:
        original_loop_claim(query, names, lines)
    lines.extend(f"#print axioms {ns}.{name}" for name in names)
    lines.extend(["end", f"end {ns}", ""])
    return "\n".join(lines), ns, names


def claim_source(prefix, query, frame, selected, native, tangent_ns=None):
    genus = query["genus"]
    source_genus = genus - 1
    size = frame["state_rank"]
    suffix = jet.sha(json.dumps(query, sort_keys=True, separators=(",", ":")).encode())[:16]
    ns = prefix + ".HandleCycles_" + suffix
    names = ["request_binding", "insertion_binding", "stable", "retained", "cycle_reduction"]
    marks = ", ".join(f"⟨{LABELS[s]}, {p}⟩" for s, p in query["insertions"])

    def vector(values):
        return jet.vector(list(map(str, values)))

    lines = [f"namespace {ns}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients",
             "noncomputable section", f"abbrev Marks := Fin {len(selected['indices'])}",
             "abbrev Cut := Option (Option Marks)",
             f"def request : SurfaceQuery X := ⟨{genus}, {vector(query['class'])}, [{marks}]⟩",
             f"def curve : X.Curve := b{selected['class_index']}",
             f"def states : Marks → Fin {size} := {vector(selected['indices'])}",
             f"def powers : Marks → ℕ := {vector(selected['powers'])}",
             f"def insertions (s : Marks) : Fin {size} → Series := Pi.single (states s) 1",
             f"theorem request_binding : X = SurfaceTarget{nov.SURFACES[query['target']]} ∧",
             f"    request = ⟨{genus}, curve, List.ofFn (fun s : Marks ↦",
             "      ⟨SmallQuantumGeneratorComparison.state X (states s), powers s⟩)⟩ := by decide +kernel",
             "theorem insertion_binding (s : Marks) : insertions s = Pi.single (states s) 1 := rfl",
             f"theorem stable : StableArity {genus} Marks := by norm_num only [StableArity, Marks, Fintype.card_fin]",
             f"theorem retained : curve ∈ D.bounded {frame['energy_bound']} := by rw [← X.bounded_eq]; decide +kernel",
             "variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}",
             "    (N : NonseparatingPushforward C I) (psi : PsiClasses C)",
             f"    (A : StrataRealization C {source_genus} Cut) (Z : StrataRealization C {genus} Marks)",
             "    (glue : A.NonseparatingCompatible Z N stable)"]
    if native:
        names.append("native_class")
        lines.extend(["theorem native_class :",
                      f"    frameCertified.surfaceClass certified curve retained {genus} Z insertions =",
                      "      (PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.certified X)",
                      f"        curve retained {genus} Z insertions :=",
                      "  GiventalNovikovRestriction.surfaceClass_at_order (le_refl (PrimitiveNovikovWindow.bound X))",
                      "    frameCertified (PrimitiveNovikovWindow.frame X) certified curve retained",
                      "    (PrimitiveNovikovWindow.certified X) native_norm native_inverseNorm native_loop",
                      "    native_translation native_forward insertions insertions (fun _ _ _ _ ↦ rfl) Z"])
    if tangent_ns:
        codec.require(not any(query["class"]), "A native tangent jet identifies only the zero curve")
        surface = next(name for label, name, _ in jet.FRAMES if label == query["target"])
        names.append("native_tangent_class")
        lines.extend(["theorem native_tangent_class :",
                      f"    frameCertified.surfaceClass certified curve retained {genus} Z insertions =",
                      f"      GiventalGraphAction.graphClass {tangent_ns}.certified {genus} Z",
                      f"        (fun m ↦ SurfaceFrames.{surface}.request.restrictions.mulVec",
                      "          (fun i ↦ insertions m i 0)) := by",
                      f"  exact tangent_surface_at_order curve retained (by decide +kernel) {genus} Z insertions"])
    if "node_psi" in query:
        names.remove("cycle_reduction")
        return node_claim(query, names, ns, lines)
    premises = []
    if genus == 1:
        premises = ["    (F : SeparatingPushforward C I) (B : GluingForgetfulCompatibility F N)"]
    elif genus == 2:
        premises = ["    (F : SeparatingPushforward C I) (U : ForgetfulPushforward C I)",
                    "    (B : GluingForgetfulCompatibility F N) (H : PsiBoundaryExpansion.TailForgetCompatible C)",
                    "    (volume : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)",
                    "    (hodge : C.H 2 (Fin 1)) (picard : algebraMap ℚ Coefficient 20 • hodge =",
                    "      LoopSquareGysin.outerPush N 1 + algebraMap ℚ Coefficient 4 • LoopSeparatingGysin.separatingPush F 1)",
                    "    (hodgePull : LoopSquareGysin.outerPull C hodge =",
                    "      algebraMap ℚ Coefficient (1 / 24) • LoopSquareGysin.doublePush N 1)",
                    "    (mixed : LoopSeparatingGysin.MixedGysinCompatible N)"]
    lines.extend(["include glue in", "theorem cycle_reduction", *premises, "    :",
                  f"    let L := C.nonseparating {source_genus} Marks stable",
                  f"    let tr := I.integrate {source_genus} Cut (StableArity.double_option_iff.mpr stable)",
                  f"    let t := psi.monomial {genus} Marks stable powers",
                  f"    tr (L (frameCertified.surfaceClass certified curve retained {genus} Z insertions) * L t) ="])
    if genus == 2:
        lines.extend(["      GiventalGenusTwoHandlePicard.boundaryScalar I (GiventalGenusTwoHandlePicard.picardTest U F",
                      "        Marks (L t * frameCertified.surfaceCycleNormalization certified curve retained A insertions)) +"])
    elif genus > 2:
        lines.extend([f"      tr ((L t * L (N.push {source_genus} Marks stable 1)) *",
                      "        frameCertified.surfaceCycleNormalization certified curve retained A insertions) +"])
    lines.append("      tr (L (frameCertified.surfaceCompactTypeClass certified curve retained Z insertions) * L t) :=")
    if genus == 1:
        lines.append("  frameCertified.surface_elliptic_handle_ambient certified curve retained B stable A Z glue")
    elif genus == 2:
        lines.extend(["  frameCertified.surface_genusTwo_handle_scalar certified curve retained U B H volume hodge",
                      "    picard hodgePull mixed A Z glue"])
    else:
        lines.append("  frameCertified.surface_handle_ambient certified curve retained N stable A Z glue")
    lines.append(f"    insertions (psi.monomial {genus} Marks stable powers)")
    if genus == 1 and frame["order"] == 1:
        names.append("inverse_metric_sewing")
        lines.extend([f"local instance : Algebra ℚ (GiventalNovikovEdge.Coefficients D Coefficient {frame['energy_bound']}) :=",
                      f"  GiventalNovikovEdge.rationalAlgebra D Coefficient {frame['energy_bound']}",
                      "theorem inverse_metric_sewing (U : ForgetfulPushforward C I)",
                      "    (F : SeparatingPushforward C I) (V : ∀ j M, [Fintype M] → StrataRealization C j M)",
                      "    (upper : GiventalEllipticDivisorShapes.HandleDivisorRealization U F N psi V stable)",
                      "    (lower : GiventalEllipticHandleLower.Geometry U F N psi V stable _",
                      "      (GiventalEllipticSelfPullback.numbering stable)) :",
                      "    C.nonseparating 0 Marks stable (frameCertified.surfaceClass certified curve retained 1",
                      "      (V 1 Marks) insertions) =",
                      "      ∑ i, (GiventalNovikovGraphAction.factors certified).graphClass (fun x ↦",
                      f"        GiventalNovikovGraphAction.coeffAt ⟨curve, retained⟩ (GiventalNovikovEdge.project D {frame['energy_bound']}",
                      "          (inverseNorm i) * x)) 0 (V 0 Cut) (GiventalEllipticHandleContraction.inputs i",
                      "            (fun s ↦ Matrix.mulVec P (insertions s))) :=",
                      "  frameCertified.surface_elliptic_handle_sewing certified curve retained U F N psi V stable",
                      "    upper _ (GiventalEllipticSelfPullback.numbering stable) lower insertions"])
        names.extend(["surface_metric_inverse", "surface_basis_sewing"])
        lines.extend(["theorem surface_metric_inverse :",
                      f"    eta.map (GiventalNovikovEdge.project D {frame['energy_bound']}) * frameCertified.surfaceInverseMetric certified = 1 ∧",
                      f"    frameCertified.surfaceInverseMetric certified * eta.map (GiventalNovikovEdge.project D {frame['energy_bound']}) = 1 :=",
                      "  ⟨frameCertified.mul_surfaceInverseMetric certified, frameCertified.surfaceInverseMetric_mul certified⟩",
                      "theorem surface_basis_sewing (U : ForgetfulPushforward C I)",
                      "    (F : SeparatingPushforward C I) (V : ∀ j M, [Fintype M] → StrataRealization C j M)",
                      "    (upper : GiventalEllipticDivisorShapes.HandleDivisorRealization U F N psi V stable)",
                      "    (lower : GiventalEllipticHandleLower.Geometry U F N psi V stable _",
                      "      (GiventalEllipticSelfPullback.numbering stable)) :",
                      "    C.nonseparating 0 Marks stable (frameCertified.surfaceClass certified curve retained 1",
                      "      (V 1 Marks) insertions) = ∑ j, ∑ k, ∑ b : ↥(D.splittings curve),",
                      "        GiventalNovikovGraphAction.coeffAt ⟨b.val.1, (GiventalNovikovJet.split_bounded retained b.val b.property).1⟩",
                      "          (frameCertified.surfaceInverseMetric certified j k) • frameCertified.surfaceClass certified b.val.2",
                      "            (GiventalNovikovJet.split_bounded retained b.val b.property).2 0 (V 0 Cut)",
                      "            (GiventalGraphNode.nodeInputs insertions (Pi.single j 1) (Pi.single k 1)) :=",
                      "  frameCertified.surface_elliptic_handle_surface_basis certified curve retained U F N psi V stable",
                      "    upper _ (GiventalEllipticSelfPullback.numbering stable) lower insertions"])
    lines.extend(f"#print axioms {ns}.{name}" for name in names)
    lines += ["end", f"end {ns}", ""]
    return "\n".join(lines), ns, names


def claim_imports(names):
    if "original_loop_packet" in names:
        return (IMPORTS + "import AxiomaticGW.GKM.GiventalEllipticBranchMonomial\n"
                + "import AxiomaticGW.GKM.SurfacePacketEllipticNodeTerm\n")
    if "branch_reduction" in names:
        return IMPORTS + "import AxiomaticGW.GKM.GiventalEllipticBranchMonomial\n"
    if "inverse_metric_sewing" in names:
        return IMPORTS + "import AxiomaticGW.GKM.SurfacePacketMetricContraction\n"
    return IMPORTS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--calibration", required=True, type=Path)
    parser.add_argument("--certificate", required=True, type=Path)
    bindings = parser.add_mutually_exclusive_group()
    bindings.add_argument("--native", action="store_true", help="Bind the entire finite class to the pinned native jet")
    bindings.add_argument("--native-tangent", type=Path,
                          help="Bind the complete truncated zero-curve class to a signed tangent jet")
    args = parser.parse_args()
    codec.require(args.certificate.suffix == ".lean", "Certificate output must be a .lean file")
    raw, packet_bytes, held = (p.read_bytes() for p in (args.request, args.packet, args.calibration))
    query, frame = jet.decode(raw), jet.decode(held)["request"]
    selected = handle_request(query, frame)
    packet = nov.check(packet_bytes, query["target"], frame["order"], frame["energy_bound"], held)
    tangent_ns = None
    provenance = {}
    if args.native_tangent:
        import gkm_tangent_calibration as tangent
        codec.require(not any(query["class"]), "A native tangent jet identifies only the zero curve")
        tangent_bytes = args.native_tangent.read_bytes()
        tangent.check(held, tangent_bytes, query["target"], frame["order"], frame["energy_bound"])
        source, tangent_ns, prefix = tangent.combined_source(jet.decode(tangent_bytes), packet, held)
        surface = next(name for label, name, _ in jet.FRAMES if label == query["target"])
        source += tangent.finite_surface_binding(frame["order"], frame["state_rank"], surface,
                                                 frame["energy_bound"], tangent_ns, prefix)
        checks = tangent.combined_audits(frame["order"], tangent_ns, prefix, "tangent_surface_at_order")
        provenance["native_jet_sha256"] = jet.sha(tangent_bytes)
        if frame["order"] >= 3:
            provenance[tangent.GENUS_TWO_HODGE] = prefix + "." + tangent.GENUS_TWO_HODGE
    else:
        source, prefix, _, stages, _ = packet_proof(query["target"], packet_bytes, packet, held, frame,
                                                    native=args.native)
        checks = [audit for _, _, stage_checks in stages for audit in stage_checks]
        if not checks:
            checks = [(prefix, nov.audited_theorems(frame["order"]))]
    claim, ns, names = claim_source(prefix, query, frame, selected, args.native, tangent_ns)
    certificate = claim_imports(names) + source + "\n" + claim
    with tempfile.TemporaryDirectory(prefix="gw-handle-cycles-") as tmp:
        verify_stage(Path(tmp), "HandleCycles", certificate, [*checks, (ns, names)])
    args.certificate.write_text(certificate, encoding="utf-8")
    if "original_loop_psi" in query:
        provenance["loop_pairing_factor"] = internal_loop_pairing(selected["powers"], *query["node_psi"])
    print(json.dumps({**provenance, "request": query, "request_sha256": jet.sha(raw), "packet_sha256": jet.sha(packet_bytes),
                      "calibration_sha256": jet.sha(held), "certificate_sha256": jet.sha(certificate.encode()),
                      "loop_order": frame["order"], "normalization_genus": query["genus"] - 1,
                      "audited_theorems": sum(len(group) for _, group in checks) + len(names),
                      **{name: ns + "." + name for name in names}}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)

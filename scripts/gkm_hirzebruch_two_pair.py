"""Bind one elliptic generator query to the complete F1 energy-two calibration."""

from export_admcycles_certificate import rational_text
from gkm_primitive_quadratic_replay import combine, elliptic_evidence


AUDITS = ("submitted_pair_class", "submitted_pair", "imported_pair")


def pair_conclusion(ns, inventory, query, selected, value):
    """Use the full Mori vector, including for the ruling at the same energy as 2E."""
    j, l = selected["indices"]
    a, b = selected["powers"]
    d = query["class"].index(1)
    limit = rational_text(value)
    native = f"X {d} (generator_member {d}) frameCertified certified (native_generator {d})"
    fan = f"{inventory}.recordedClass G.forget G.sep G.irr G.psi"
    hodge = f"({inventory}.hodge_inventory G.forget G.sep G.irr G.psi L H hL).symm"
    args = f"{j} {l} {a} {b}"
    ops = "(ops : EllipticPairTopVolumes.Operations G)"
    needs_top = min(a, b) == 0
    top = "(fun _ ↦ ops)" if needs_top else "(by intro h; omega)"
    use_ops = ops if needs_top else ""
    result = f"""result = G.integration.integrate 1 _ stable ({fan}) ∧
    Specializes result ({limit}) ∧
    SurfaceGenusOne.queryValue? {inventory}.request = some ({limit})"""
    detect = "(detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)"
    checks = "\n".join(f"#print axioms {ns}.{name}" for name in AUDITS)
    return f"""
namespace {ns}
noncomputable section
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open _root_.AxiomaticGW.GKM.SmallQuantumGeneratorComparison (generator)
open _root_.AxiomaticGW.GKM.EllipticPairStabilization (stable)
open _root_.AxiomaticGW.GKM.EquivariantCalibrationReplay (accepted request)
open scoped Matrix

variable {{C : StableCurveCohomology Coefficient}}
    {{Z : StrataRealization C 1 (Fin 2)}} {{V : StrataRealization C 0 (Fin 4)}}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include L hL

/-- The literal calibrated packet gives the stabilized localization class. -/
theorem submitted_pair_class {ops}
    {detect} :
    EllipticPairHodge.packetDescendantClass X frameCertified certified Z G.psi
      (GeneratorProjection.zero_mem_window X) (by decide)
      (generator X {d}) (generator_member {d}) (GeneratorProjection.calibration X)
      {a} {b} (Pi.single {j} 1) (Pi.single {l} 1) =
    {fan} :=
  (GeneratorProjection.elliptic_pair_class {native}
    G L H hL ops detect (GeneratorProjection.zero_mem_window X) {args}).trans
    {hodge}

/-- Integration and ordinary specialization without a detection hypothesis. -/
theorem submitted_pair {use_ops} :
    let result := stableDescendant stable Z G.psi G.integration (GeneratorProjection.calibration X)
      (by decide) (generator X {d}) (generator_member {d}) ![{a}, {b}] ![Pi.single {j} 1, Pi.single {l} 1]
    {result} := by
  have he := GeneratorProjection.elliptic_pair_all {native}
    G L H hL {args} {top}
  have eq := he.trans (congrArg (G.integration.integrate 1 _ stable) {hodge})
  dsimp only [stableDescendant]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact {inventory}.ordinary_inventory G.forget G.sep G.irr G.psi L

/-- An imported class family can be compared on just the two contributing
curves. Its geometric identification and the tail comparison are inputs. -/
theorem imported_pair {ops}
    {detect}
    (F : FixedPointClassInput (accepted X) X.effective C)
    (h₀ : ∀ i : Fin 2 → Fin 4, F.family.omega 1 _ stable 0
        (fun s ↦ (request X).restrictions.col (i s)) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable (fun s ↦ (request X).restrictions.col (i s)))
    (hβ : ∀ j l : Fin 4, F.family.omega 1 _ stable (generator X {d})
        ![(request X).restrictions.col j, (request X).restrictions.col l] =
      EllipticPairHodge.classValue X G.forget G.sep G.psi H {d} j l 0 0)
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (hc : ∀ k, 0 < k → k ≤ {max(a, b)} →
      cal k (generator X {d}) = GeneratorProjection.calibration X k (generator X {d})) :
    let result := CurveClassCohFT.reduce X.effective F.inBasis cal G.psi G.integration 1 stable
      Finset.univ.toList (generator X {d}) ![{a}, {b}] 0 ![Pi.single {j} 1, Pi.single {l} 1]
    {result} := by
  dsimp only
  rw [GeneratorProjection.imported_reduce {native}
    G L H hL ops detect F h₀ hβ cal {args} hc]
  exact submitted_pair G H L hL{" ops" if needs_top else ""}

{checks}
end
end {ns}
"""


def bind(source, ns, request, directory, **pins):
    evidence, owner, checked, selected, value, info = elliptic_evidence(directory, request, **pins)
    conclusion = pair_conclusion(ns, owner, info["query"], selected, value)
    linked = "import AxiomaticGW.GKM.Fixtures.GeneratorPairImport\n" + combine(source, evidence, conclusion)
    info.update(geometric_comparison="required", class_comparison_requires_top_detection=True,
                integral_requires_top_operations=min(selected["powers"]) == 0,
                imported_primary_classes=[[0, 0], info["query"]["class"]],
                imported_calibration_order=max(selected["powers"]))
    return linked, (owner, checked), info

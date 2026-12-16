"""Bind one elliptic cover query to the complete F1 energy-two calibration."""

from export_admcycles_certificate import rational_text
from gkm_primitive_quadratic_replay import combine, elliptic_evidence


AUDITS = ("submitted_cover_class", "submitted_cover", "imported_cover")


def cover_conclusion(ns, inventory, query, selected, value):
    """Use the submitted primary and the two surviving orders of its calibrated tails."""
    j, = selected["indices"]
    n, = selected["powers"]
    d = query["class"].index(1)
    limit = rational_text(value)
    native = f"X {d} (generator_member {d}) frameCertified certified (native_generator {d})"
    fan = f"{inventory}.recordedClass U ψ"
    result = f"""result = I.integrate 1 _ GenusOnePsi.stableArity ({fan}) ∧
    Specializes result ({limit}) ∧
    SurfaceGenusOne.queryValue? {inventory}.request = some ({limit})"""
    checks = "\n".join(f"#print axioms {ns}.{name}" for name in AUDITS)
    return f"""
namespace {ns}
noncomputable section
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open _root_.AxiomaticGW.GKM.SmallQuantumGeneratorComparison (generator)
open _root_.AxiomaticGW.GKM.EquivariantCalibrationReplay (accepted request)

variable {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)
    (L : EllipticCoverStabilization.Laws U ψ)

include H L

/-- The literal packet gives the whole stabilized one-marked class. -/
theorem submitted_cover_class :
    GeneratorProjection.ellipticClass X {d} (generator_member {d}) frameCertified certified
      Z ψ (Pi.single {j} 1) {n} = {fan} :=
  (GeneratorProjection.elliptic_cover_class {native} Z ψ U N H L {j} {n}).trans
    ({inventory}.canonical_inventory U ψ).symm

/-- Integrate the bounded recursion before taking its ordinary limit. -/
theorem submitted_cover :
    let result := stableDescendant GenusOnePsi.stableArity Z ψ I (GeneratorProjection.calibration X)
      (by decide) (generator X {d}) (generator_member {d}) (fun _ ↦ {n}) (fun _ ↦ Pi.single {j} 1)
    {result} := by
  dsimp only [stableDescendant]
  rw [← GeneratorProjection.integrate_elliptic X {d} (generator_member {d}) frameCertified certified
    Z ψ I (Pi.single {j} 1) {n}, submitted_cover_class Z ψ U N H L]
  exact ⟨rfl, {inventory}.ordinary_inventory U ψ L H.integrate_psi⟩

/-- Agreement with the imported fixed-point primary tensors and positive
two-point operators suffices at the selected generator and arity. -/
theorem imported_cover (F : FixedPointClassInput (accepted X) X.effective C)
    (h₀ : ∀ i : Fin 4, F.family.omega 1 _ GenusOnePsi.stableArity 0 (fun _ ↦ (request X).restrictions.col i) =
      EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions.col i))
    (hβ : ∀ i : Fin 4, F.family.omega 1 _ GenusOnePsi.stableArity (generator X {d})
        (fun _ ↦ (request X).restrictions.col i) =
      PrimitiveElliptic.classValue X {d} U N ψ 0 ((request X).restrictions.col i))
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (hc : ∀ k, 0 < k → k ≤ {n} →
      cal k (generator X {d}) = GeneratorProjection.calibration X k (generator X {d})) :
    let result := CurveClassCohFT.reduce X.effective F.inBasis cal ψ I 1 GenusOnePsi.stableArity
      Finset.univ.toList (generator X {d}) (fun _ ↦ {n}) 0 (fun _ ↦ Pi.single {j} 1)
    {result} := by
  dsimp only
  rw [GeneratorProjection.imported_cover_reduce {native}
    Z ψ U N H F h₀ hβ cal {j} {n} hc]
  exact submitted_cover Z ψ U N H L

{checks}
end
end {ns}
"""


def bind(source, ns, request, directory, **pins):
    evidence, owner, checked, selected, value, info = elliptic_evidence(directory, request, markings=1, **pins)
    conclusion = cover_conclusion(ns, owner, info["query"], selected, value)
    linked = "import AxiomaticGW.GKM.Fixtures.GeneratorEllipticImport\n" + combine(source, evidence, conclusion)
    info.update(geometric_comparison="required", class_comparison_requires_top_detection=False,
                imported_primary_classes=[[0, 0], info["query"]["class"]],
                imported_calibration_order=selected["powers"][0])
    return linked, (owner, checked), info

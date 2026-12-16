/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GenusTwoMarkedBaseChange
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeGeometricVertex
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeNormalizedPacket
public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDiagonal
public import AxiomaticGW.GW.Descendants.Basic

/-! # Genus-two degree-zero surface ancestors with two markings

Both evaluation maps of a constant map evaluate at the same target point.
The primitive geometric input identifies the unintegrated class with the
fixed-point sum of the two normalized Hodge factors. This one class identity
applies to arbitrary cotangent powers at both markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoClassicalPairGeometry
open EquivariantCoefficients GenusTwoLocalizationClass TensorProduct PsiBoundaryExpansion
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent)
open EquivariantCalibrationReplay (request)
open ExceptionalGenusTwoVertexValues (seed)
open Matrix

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ} {D : HodgeClasses CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}

/-- Rational stable-curve geometry for computing Hodge integrals. The tautological
relations are imposed before integrating and the only numerical volume is in genus zero. -/
structure CurveGeometry (PQ : PsiClasses CQ) (IQ : StableCurveIntegration CQ)
    (D : HodgeClasses CQ) where
  /-- Pullback of Hodge Chern classes under forgetting and relabelling. -/
  natural : D.Natural
  /-- Proper pushforward on the universal curve. -/
  forget : ForgetfulPushforward CQ IQ
  /-- Pushforward from a separating boundary. -/
  separating : SeparatingPushforward CQ IQ
  /-- Pushforward from a nonseparating boundary. -/
  loop : NonseparatingPushforward CQ IQ
  /-- The cotangent comparison on forgetting a marking. -/
  psiForget : PsiForgetFormula PQ
  /-- The cotangent correction has the original rational-tail boundary realization. -/
  tails : TailCompatible psiForget separating loop
  /-- Forgetting is compatible with the rational-tail gluing maps. -/
  tailForget : TailForgetCompatible CQ
  /-- Pushforward in the forgetful square across a separating divisor. -/
  squareForget : ForgetfulSquareCompatibility forget separating
  /-- Compatibility of forgetful maps with both clutching pushforwards. -/
  gluing : GluingForgetfulCompatibility separating loop
  /-- Realization of decorated strata. -/
  strata : ∀ g S, [Fintype S] → StrataRealization CQ g S
  /-- The genus-two Picard relation for the first Hodge class. -/
  picard : GenusTwoHodgePicardMoments.PicardRealization D separating loop strata
  /-- Hodge restrictions on the boundary normalizations. -/
  normalization : GenusTwoHodgeNormalization.Normalization D loop
  /-- The second Hodge class and the three terms in its checked boundary relation. -/
  second : GenusTwoHodgeNormalizedPacket.SecondRealization D separating loop strata
  /-- The one-marked elliptic cotangent relation. -/
  elliptic : GenusTwoHodgeGeometricVertex.EllipticPsi PQ separating loop strata
  /-- Integration of the fundamental class on the three-marked rational curve. -/
  volume : IQ.integrate 0 (Option Bool) tailStable 1 = 1
  /-- Degree of the dualizing line on an unmarked genus-two curve. -/
  kappa : PQ.kappa forget 2 (Fin 0) (stable 0) 0 = 2
  /-- Point-target recursion for rational cotangent integrals. -/
  dvv : PointTarget.DVVRecursion PQ IQ

/-- Apply the checked geometric vertex theorem, deriving the rank-two square
from the second-Chern boundary packet. -/
theorem CurveGeometry.integral (R : CurveGeometry PQ IQ D) {L : Type*} [Field L] [CharZero L]
    (p q : ℕ) (u v : L) :
    integrate IQ 2 (integrand D PQ [p,q] u v Fin.elim0) =
      GenusTwoLocalizationVertex.reduced seed [p,q] u v Fin.elim0 :=
  GenusTwoHodgeGeometricVertex.integrated_vertex (D := D) (I := IQ) (A := R.strata) (L := L)
    (f := 0) R.natural R.forget R.separating R.loop PQ
    R.psiForget R.tails R.tailForget R.squareForget R.gluing R.picard R.normalization R.elliptic
    R.volume R.kappa (GenusTwoHodgeNormalizedPacket.square (A := R.strata) R.picard
      R.normalization R.second) R.dvv [p,q] u v Fin.elim0

variable (X : SurfaceTarget) (B : MarkedBaseChange PQ IQ P I 2)

/-- The constant-map Hodge class on the two-marked curve. The arguments give the
two insertions in fixed-point coordinates. -/
def fixedPointClass (D : HodgeClasses CQ) (a b : Index X → Coefficient) : C.H 2 (Fin 2) :=
  ∑ i, (a i * b i) • B.lift (hodgeFactor D 2 (tangent X i 1) * hodgeFactor D 2 (tangent X i 0))

variable (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)

/-- The geometric constant-map localization identity, expressed once at the level of
cohomology for arbitrary insertions. -/
def RealizesClass (D : HodgeClasses CQ) : Prop :=
  ∀ a : Fin 2 → Index X → Coefficient, Ω.omega 2 (Fin 2) (stable 2) 0 a =
    fixedPointClass X B D ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1)

/-- The two-marked ancestor in every pair of cotangent powers, as a fixed-point sum
of the vertex calculator with its finite audited rational Hodge seeds. -/
theorem ancestor (R : CurveGeometry PQ IQ D) (H : RealizesClass X B Ω D)
    (a : Fin 2 → Index X → Coefficient) (p : Fin 2 → ℕ) :
    Ω.ancestorInvariant P I 2 (Fin 2) (stable 2) 0 p a =
      ∑ i, (((request X).restrictions *ᵥ a 0) i * ((request X).restrictions *ᵥ a 1) i) *
        GenusTwoLocalizationVertex.reduced seed [p 0,p 1] (tangent X i 0) (tangent X i 1)
          Fin.elim0 := by
  rw [Ω.ancestorInvariant_apply, H, fixedPointClass, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, B.pair_hodge, R.integral]

end AxiomaticGW.GKM.GenusTwoClassicalPairGeometry

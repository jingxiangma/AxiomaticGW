/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveFirst
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMoment

/-! # A first-power comparison for an ungraded curve-class CohFT

The ordinary surface grading need not hold over localized coefficients.
Here the zero-curve graph identifies the only possible tail correction.
The positive-curve hypothesis is the infinitesimal action formula for the
marked ancestor. The conclusion specifies exactly when the calibrated
descendant agrees with the fixed-locus evaluation on the surface basis.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicGeometry

open EquivariantCoefficients EquivariantCalibrationReplay Matrix RelationCertificate
open BlowupQuantumIdempotents (Index Direction)
open GenusTwoClassicalComparison (graph PacketRelations)
open GenusTwoClassicalCubicRows (columns cubic)
open GenusTwoLocalizationClass (stable)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicConnection (variation ClassicalPart Equation)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveCubicMoment (predicted)
open GenusTwoCubicMoment (evaluate)

variable (X : SurfaceTarget) (d : Direction X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (Z : StrataRealization CQ 2 (Fin 1)) (hZ : PacketRelations Z.map)
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)
    (Y : Mat X)

/-- Calibrated reduction in the original basis for one labelled cotangent insertion. -/
def descendant (a : Index X → Coefficient) : Coefficient :=
  CurveClassCohFT.reduce X.effective F cal P I 2 (stable 1) Finset.univ.toList
    (generator X d) 1 0 (fun _ ↦ a)

include hZ in
/-- The two geometric identifications concern different curve classes.
The first is only needed on the attached state. The second compares an
ancestor with the infinitesimal calculation, before any localization test. -/
theorem descendant_eq (a : Index X → Coefficient)
    (hzero : F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ cal 1 (generator X d) a) =
      L.lift (graph Z.map X ((request X).restrictions *ᵥ cal 1 (generator X d) a)))
    (hact : I.integrate 2 (Fin 1) (stable 1)
      (F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) *
        P.psi 2 (Fin 1) (stable 1) 0) =
      predicted X d (evaluate PQ IQ Z) Y ((request X).restrictions *ᵥ a)) :
    descendant X d F P I cal a =
      predicted X d (evaluate PQ IQ Z) Y ((request X).restrictions *ᵥ a) :=
  (GenusTwoPrimitiveFirst.descendant_eq_integral X d F P I cal a Z hZ L hzero).trans hact

include hZ in
/-- Matching the complete ordered basis of native wall sums is equivalent
to the normalized cubic coefficient in this particular curve direction.
The rational normalization is supplied by `GenusTwoCubicMoment.evaluate_cubic`. -/
theorem descendant_iff
    (h : evaluate PQ IQ Z (interpret columns cubic) = 1 / 24)
    (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y)
    (hzero : ∀ j, F.omega 2 (Fin 1) (stable 1) 0
      (fun _ ↦ cal 1 (generator X d) (Pi.single j 1)) =
      L.lift (graph Z.map X
        ((request X).restrictions *ᵥ cal 1 (generator X d) (Pi.single j 1))))
    (hact : ∀ j, I.integrate 2 (Fin 1) (stable 1)
      (F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ Pi.single j 1) *
        P.psi 2 (Fin 1) (stable 1) 0) =
      predicted X d (evaluate PQ IQ Z) Y ((request X).restrictions.col j)) :
    PrimitiveCubicTransport.cubic X d = variation X d Y ↔
      ∀ j, descendant X d F P I cal (Pi.single j 1) =
        PrimitiveCubicLocalization.value X d ((request X).restrictions.col j) := by
  rw [PrimitiveCubicMoment.basis_iff X d _ Y hY hQ h]
  apply forall_congr'
  intro j
  rw [descendant_eq X d F P I cal Z hZ L Y _ (hzero j) (by rw [mulVec_single_one, hact]),
    mulVec_single_one]

end AxiomaticGW.GKM.PrimitiveCubicGeometry

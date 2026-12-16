/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.Fixtures.GeneratorClassImport
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticComparison

/-! # The one-marked reduction for an imported fixed-point CohFT

The classical and generator identities test every restriction column
separately. The power bound only concerns calibration at the generator.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open Matrix
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)
open PrimitiveNovikovWindow (EllipticRealization)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z ψ U N)
    (F : FixedPointClassInput (accepted X) X.effective C)

include native H

/-- Two finite lists of primary classes and the required positive
two-point operators identify the imported reduction with the packet. -/
theorem imported_cover_reduce
    (h₀ : ∀ i : Index X, F.family.omega 1 _ stableArity 0
        (fun _ ↦ (request X).restrictions.col i) =
      EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions.col i))
    (hβ : ∀ i : Index X, F.family.omega 1 _ stableArity (generator X d)
        (fun _ ↦ (request X).restrictions.col i) =
      PrimitiveElliptic.classValue X d U N ψ 0 ((request X).restrictions.col i))
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (j : Index X) (n : ℕ)
    (hc : ∀ k, 0 < k → k ≤ n → cal k (generator X d) = calibration X k (generator X d)) :
    CurveClassCohFT.reduce X.effective F.inBasis cal ψ I 1 stableArity Finset.univ.toList
        (generator X d) (fun _ ↦ n) 0 (fun _ ↦ Pi.single j 1) =
      PacketDescendant.descendant f jet stableArity Z ψ I (calibration X) (by decide)
        (generator X d) hb (fun _ ↦ n) (fun _ ↦ Pi.single j 1) := by
  have flat (β : X.Curve) (i : Index X) :
      F.inBasis.omega 1 _ stableArity β (fun _ ↦ Pi.single i 1) =
        F.family.omega 1 _ stableArity β (fun _ ↦ (request X).restrictions.col i) := by
    change F.family.omega 1 _ stableArity β
      (fun _ ↦ (tables X).restrictions *ᵥ Pi.single i 1) = _
    simp only [(accepted X).restrictions_eq, Matrix.mulVec_single_one]
  have constant (i : Fin 1 → Index X) : i = fun _ ↦ i 0 := by
    funext s
    rw [Subsingleton.elim s 0]
  refine reduce_eq X d hb f jet stableArity Z ψ I (by decide) F.inBasis cal ?_ ?_ n hc _ _
    (fun _ ↦ le_rfl)
  · apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    rw [constant i]
    simp only [Pi.basisFun_apply, flat, h₀, GiventalNovikovFrame.Certified.flatTensor_apply,
      elliptic_zero X d hb f jet native Z ψ U N H, Matrix.mulVec_single_one]
  · apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    rw [constant i]
    simp only [Pi.basisFun_apply, flat, hβ, GiventalNovikovFrame.Certified.flatTensor_apply,
      elliptic_primary_flat X d hb f jet native Z ψ U N H]

end AxiomaticGW.GKM.GeneratorProjection

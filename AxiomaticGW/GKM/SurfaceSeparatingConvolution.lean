/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovMetricConvolution
public import AxiomaticGW.GKM.GiventalNodeFactorization

/-! # The two components of a separating cut in the finite Novikov ring

The contraction inserts a shared idempotent and its inverse norm. Extraction
takes place after both graph coefficients have entered the product.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open TautologicalStratum GiventalNovikovEdge GiventalNovikovJet GiventalGraphAction
open GiventalNodeFactorization (insertFlag)
open scoped TensorProduct

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {S U : Type} [Fintype S] [Fintype U] {C : StableCurveCohomology K}

/-- Both graph sums use rational weights in the same finite Novikov ring. -/
local instance surfaceSeparatingConvolutionRat : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- The ordered cut expression before identifying it with any geometric pullback.
The two realizations and the two systems of old markings are independent. -/
def separatingCut (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C l (Option S)) (V : StrataRealization C r (Option U))
    (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K) :
    C.H l (Option S) ⊗[K] C.H r (Option U) := by
  classical
  exact ∑ x ∈ boundedStrata (Option S) l n, ∑ y ∈ boundedStrata (Option U) r n,
    coeffAt ⟨β, hb⟩ (∑ i, project D E (h i) *
      ((factors c).stratumCoefficient x (insertFlag i a) *
       (factors c).stratumCoefficient y (insertFlag i b))) •
      (Z.map (StrataModule.basis x) ⊗ₜ[K] V.map (StrataModule.basis y))

end AxiomaticGW.GKM.GiventalNovikovGraphAction

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicCertificate

/-! # The marked cotangent moment of the cubic logarithm

The one-marked genus-two cubic vector realizes as 120 λ₁λ₂. Testing it against
the marked cotangent line measures one infinitesimal cubic generator over ℚ.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoCubicMoment

open RelationCertificate GenusTwoClassicalCubicRows GenusTwoClassicalCubic
open GenusTwoLocalizationClass GenusTwoHodgeNormalization
open PointTarget.DVVCalculation

variable {C : StableCurveCohomology ℚ}

/-- Realize the one-marked stratum, multiply by ψ₁ and integrate on the same curve space. -/
def evaluate (P : PsiClasses C) (I : StableCurveIntegration C)
    (Z : StrataRealization C 2 (Fin 1)) : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ :=
  ((I.integrate 2 (Fin 1) (stable 1)).comp
    (LinearMap.mulRight ℚ (P.psi 2 (Fin 1) (stable 1) 0))).comp Z.map

variable {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The cubic and boundary witnesses identify the class before the Hodge moment is taken. -/
theorem evaluate_cubic (P : PsiClasses C)
    (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) (hb : bothRefinements.Compatible A F N)
    (hc : ∀ i, cubicWitness.weights i ≠ 0 → (A 2 (Fin 1)).map (interpret columns (rows i)) = 0)
    (hw : ∀ i, boundaryWitness.weights i ≠ 0 → (A 2 (Fin 1)).map (interpret columns (rows i)) = 0)
    (dvv : PointTarget.DVVRecursion P I) (zero : value P I 0 [0, 0, 0] = 1)
    (one : value P I 1 [1] = 1 / 24) :
    evaluate P I (A 2 (Fin 1)) (interpret columns cubic) = 1 / 24 := by
  have h := first_second_marked P F N E B dvv zero one
  change I.integrate 2 (Fin 1) (stable 1)
    (((D.first 1 : C.H 2 (Fin 1)) * D.second 1) * P.monomial 2 _ (stable 1) [1].get) = _ at h
  rw [PsiClasses.monomial, Fin.prod_univ_one, show ([1] : List ℕ).get 0 = 1 from rfl,
    pow_one] at h
  rw [evaluate, LinearMap.comp_apply, cubic_packet _ hc, realized_hodge B E hb hw, map_smul,
    LinearMap.comp_apply, LinearMap.mulRight_apply, h, smul_eq_mul]
  norm_num

end AxiomaticGW.GKM.GenusTwoCubicMoment

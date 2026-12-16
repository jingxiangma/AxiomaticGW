/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeDVV

/-! # The genus-two one-point cotangent integral over the rationals

The finite DVV expansion for the profile `[4]` computes the integral on the
one-marked stable-curve space from the three-point volume and the elliptic one-point seed.
-/

@[expose] public section

namespace AxiomaticGW.GKM.GenusTwoQuarticNormalization
open PointTarget.DVVCalculation

/-- The normalized point-target DVV equation gives the top cotangent integral on
the one-marked genus-two space. -/
theorem integral_eq {C : StableCurveCohomology ℚ} (P : PsiClasses C)
    (I : StableCurveIntegration C) (dvv : PointTarget.DVVRecursion P I)
    (vol : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (one : I.integrate 1 (Fin 1) PointTarget.genusOne_one_stable
      (P.psi 1 _ PointTarget.genusOne_one_stable 0) = 1 / 24) :
    I.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (P.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4)) = 1 / 1152 := by
  have zero := initial_zero P I (by decide : Fintype.card (Option Bool) = 3)
    PsiBoundaryExpansion.tailStable vol
  have h := expand_value P I dvv zero (initial_one P I one) 3 2 [4]
  have row := GenusTwoHodgeDVV.constant_rows 0
  change RationalTerms.collect (expand 3 2 [4]) = RationalTerms.term (1 / 1152) 0 at row
  rw [← RationalTerms.eval_collect, row, RationalTerms.eval_term, Multiset.map_zero,
    Multiset.prod_zero, Algebra.algebraMap_self_apply, mul_one] at h
  rw [value_of_powers P I 2 (S := Fin 1) (fun _ ↦ 4) (by decide +kernel),
    PointTarget.intersectionNumber_of_stable P I _ _ (GenusTwoLocalizationClass.stable 1)] at h
  exact h.symm

end AxiomaticGW.GKM.GenusTwoQuarticNormalization

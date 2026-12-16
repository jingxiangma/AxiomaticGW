/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointGeometryData
import AxiomaticGW.GKM.GiventalRationalTailKappa
import AxiomaticGW.GKM.GiventalEllipticHandleEvaluation

/-! # The five-point rational separating pullback

Of the ten boundary divisors, six cross the chosen split and disappear.
Three enclose its trivalent tail and leave a boundary divisor on the
four-point factor. The chosen divisor contributes its negative normal
cotangent. All formulas retain the labelled, unweighted strata.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointGeometry

open GiventalFivePointLabels TautologicalStratum
open GiventalRationalTailNested (middleStable)
open GiventalEllipticHandleEvaluation (rational_psi)
open scoped TensorProduct

local notation "three" => StableArity.zero_option_fin_two
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))} (G : Geometry Z V U)

include G

/-- The fundamental stratum pulls back to the unit. -/
theorem fundamental_pull :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (fundamental 0 _ total))) = 1 := by
  rw [G.one, map_one]

/-- The positive kappa class of the trivalent component vanishes by dimension. -/
theorem kappa_pull :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (kappaGenerator 0 _ total 1))) =
      V.map (StrataModule.basis (kappaGenerator 0 _ main 1)) ⊗ₜ[K]
        (1 : C.H 0 (Option (Fin 2))) := by
  rw [Z.map_kappaGenerator (G.family 0 _) G.forget G.psi total 1 G.kappa G.new_leg G.new_one,
    V.map_kappaGenerator (G.family 0 _) G.forget G.psi main 1 G.main_kappa
      G.main_new_leg G.main_new_one, show ((1 : ℕ+) : ℕ) = 1 by rfl,
    GiventalRationalTailKappa.pullback_right G.forget G.psi G.square G.psiForget G.tail
      G.sectionLaw main three 1 (by decide),
    C.eq_zero_of_dimension_lt 0 _ three 1 _ (G.psi.kappa_degree G.forget 0 _ three 1)
      (by decide), TensorProduct.tmul_zero, add_zero]

private theorem trivalent_psi (j : Option (Fin 2)) : G.psi.psi 0 _ three j = 0 :=
  C.eq_zero_of_dimension_lt 0 _ three 1 _ (G.psi.psi_degree 0 _ three j) (by decide)

/-- An old label on the main side retains its cotangent there. -/
theorem psi_left_pull (i : Fin 3) :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (psi (.inl i)))) =
      V.map (StrataModule.basis (mainPsi (some i))) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2))) := by
  rw [psi, mainPsi, rational_psi G.psi total Z _ G.leg G.one,
    rational_psi G.psi main V _ G.main_leg G.main_one, G.psi.separating_psi_left 0 0 _ _ main three]

/-- An old label on the trivalent tail has zero cotangent. -/
theorem psi_right_pull (j : Fin 2) :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (psi (.inr j)))) = 0 := by
  rw [psi, rational_psi G.psi total Z _ G.leg G.one,
    G.psi.separating_psi_right 0 0 _ _ main three, trivalent_psi G, TensorProduct.tmul_zero]

/-- Self-intersection contributes the negative cotangent at the main flag. -/
theorem tail_pull :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis tail)) =
      -(V.map (StrataModule.basis (mainPsi none)) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) := by
  change C.separating 0 0 _ _ main three (Z.map (StrataModule.basis
    ((fundamental 0 _ main).separating (fundamental 0 _ three)))) = _
  rw [G.join, G.main_one, G.rational_one, mainPsi,
    rational_psi G.psi main V _ G.main_leg G.main_one,
    GiventalRationalTailNormal.self_pullback_right G.sep G.psi G.baseChange G.psiForget
      G.tail G.sectionLaw main three, trivalent_psi G, TensorProduct.tmul_zero, add_zero]

/-- Each enclosing divisor leaves its residual divisor on the four-point component. -/
theorem nested_pull (i : Fin 3) :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (nested i))) =
      V.map (StrataModule.basis (GiventalFivePointLabels.inner i)) ⊗ₜ[K]
        (1 : C.H 0 (Option (Fin 2))) := by
  have h := GluingExpression.map_stratum_eq_classValue G.family G.sep G.irr _ (G.nested i)
  have h' := GluingExpression.map_stratum_eq_classValue G.family G.sep G.irr _ (G.inner i)
  rw [G.ambient] at h
  rw [G.left] at h'
  rw [nested, GiventalFivePointLabels.inner, ← GluingExpression.stratum_relabel,
    ← GluingExpression.stratum_relabel, h, h']
  exact GiventalRationalTailNested.subtail_right G.sep G.baseChange G.psi G.psiForget
    G.tail G.sectionLaw three three (choose i)

/-- A crossing divisor has no stable refinement in common with the chosen split. -/
theorem crossed_pull (i : Fin 3) (j : Fin 2) :
    C.separating 0 0 _ _ main three (Z.map (StrataModule.basis (crossed i j))) = 0 := by
  rw [← G.ambient, crossed, ← GluingExpression.stratum_relabel,
    GluingExpression.map_stratum_eq_classValue G.family G.sep G.irr _ (G.crossed i j)]
  exact GiventalRationalTailCrossing.vanishing G.sep G.baseChange G.psi G.psiForget
    G.tail G.sectionLaw (middleStable (Fin 2)) (middleStable (Fin 1)) (choose i) (chooseTwo j)

end AxiomaticGW.GKM.GiventalFivePointGeometry

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPoint

/-! # The three PPZ operations behind the four-point coefficients

The kappa weight uses the prescribed flat-unit translation. Each single psi at a leg
applies the inverse linear loop to that input. The weights on the three different
boundary strata contract the certified bivector with the two three-point vertices
and use the original WDVV labelling maps.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open Matrix EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

variable (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
variable (v : Fin 4 → Index X → Coefficient)

theorem translation_weight :
    weight X d u v 0 =
      ∑ i, ((request X).euler i)⁻¹ * u i * ∏ k, v k i := by
  have h := ((PrimitiveLoopTranslation.eq_iff X d u _).mp rfl).2
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, kernel X d u i j * (v 0 i * v 1 i * v 2 i * v 3 i)) = _
  rw [← Finset.sum_mul]
  simp only [kernel, ← Finset.mul_sum]
  have hu := congrFun h i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at hu
  rw [hu, Fin.prod_univ_four]

private theorem leg_factor (l r : Fin 4 → Coefficient) (k : Fin 4) :
    factors l r ⟨k.val+1, by omega⟩ =
      -(r k * ∏ n, (if n = k then 1 else l n)) := by
  fin_cases k <;> simp +decide [factors, Fin.prod_univ_four] <;> ring

theorem leg_weight (k : Fin 4) :
    weight X d u v ⟨k.val+1, by omega⟩ =
      -(∑ i, ((request X).euler i)⁻¹ * (PrimitiveLoopTranslation.withTranslation X d u *ᵥ v k) i *
        ∏ n, (if n = k then 1 else v n i)) := by
  simp only [weight, leg_factor, kernel, mul_neg, Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem channel_factor (l r : Fin 4 → Coefficient) (t : Fin 3) :
    factors l r ⟨t.val+5, by omega⟩ =
      (∏ n : Fin 2, l (WDVV.labels t (.inl n))) * ∏ n : Fin 2, r (WDVV.labels t (.inr n)) := by
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  fin_cases t
  · change l 0*l 1*r 2*r 3 = (l 0*l 1)*(r 2*r 3)
    ring
  · change l 0*r 1*l 2*r 3 = (l 0*l 2)*(r 1*r 3)
    ring
  · change l 0*r 1*r 2*l 3 = (l 0*l 3)*(r 2*r 1)
    ring

/-- The ordered stable-graph channels use the actual constant edge tensor on both flags. -/
theorem boundary_weight (U : Direction X → Index X → Coefficient) (t : Fin 3) :
    weight X d (U d) v ⟨t.val+5, by omega⟩ =
      ∑ i, ∑ j, (((request X).euler i)⁻¹ * ∏ n : Fin 2, v (WDVV.labels t (.inl n)) i) *
        (((request X).euler j)⁻¹ * ∏ n : Fin 2, v (WDVV.labels t (.inr n)) j) *
        (PrimitiveEdgeBivector.flagCoefficient X 0 0 U i j).snd d := by
  simp only [weight, channel_factor, kernel_eq_edge X d U]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end AxiomaticGW.GKM.PrimitiveFourPoint

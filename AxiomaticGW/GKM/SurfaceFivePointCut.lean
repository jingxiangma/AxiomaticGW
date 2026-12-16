/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.GiventalFivePointFrame
public import AxiomaticGW.GKM.GiventalFivePointCoefficients

/-! # The separating cut of the five-point rational curve

The trivalent component only contributes its fundamental class. The four-point
component retains all nine strata through codimension one. The cotangent
insertion at its node remains separate from the three old cotangent insertions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open TautologicalStratum GiventalFivePointLabels GiventalGraphAction
open GiventalFivePointCoefficients (contracted)
open StableArity (zero_option_fin_two)
open scoped TensorProduct

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}

/-- Expand the full cut at a retained curve class, extracting its coefficient
after contraction at the two flags. Every jet of order at least one suffices. -/
theorem fivePoint_cut (c : GiventalNovikovJet.Certified D E n g h R T) (hn : 1 ≤ n)
    (β : B) (hb : β ∈ D.bounded E) (V : StrataRealization C 0 (Option (Fin 3)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ main)) = 1)
    (U : StrataRealization C 0 (Option (Fin 2)))
    (hu : U.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Marks → ι → NovikovSeries D K) :
    separatingCut c β hb V U (a ∘ Sum.inl) (a ∘ Sum.inr) =
      coeffAt ⟨β, hb⟩ (contracted c a (fundamental 0 _ main)) •
        ((1 : C.H 0 (Option (Fin 3))) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      coeffAt ⟨β, hb⟩ (contracted c a (kappaGenerator 0 _ main 1)) •
        (V.map (StrataModule.basis (kappaGenerator 0 _ main 1)) ⊗ₜ[K] 1) +
      (∑ i, coeffAt ⟨β, hb⟩ (contracted c a (mainPsi (some i))) •
        (V.map (StrataModule.basis (mainPsi (some i))) ⊗ₜ[K] 1)) +
      coeffAt ⟨β, hb⟩ (contracted c a (mainPsi none)) •
        (V.map (StrataModule.basis (mainPsi none)) ⊗ₜ[K] 1) +
      ∑ i, coeffAt ⟨β, hb⟩ (contracted c a (inner i)) •
        (V.map (StrataModule.basis (inner i)) ⊗ₜ[K] 1) := by
  classical
  let t := fundamental 0 _ zero_option_fin_two
  have ht {dec : DecidableEq (Option (Fin 2))} : t ∈ boundedStrata (Option (Fin 2)) 0 n :=
    (mem_boundedStrata ..).mpr ((fundamental_codimension ..).trans_le (Nat.zero_le _))
  let f (x : TautologicalStratum 0 (Option (Fin 3))) :=
    coeffAt ⟨β, hb⟩ (contracted c a x) •
      (V.map (StrataModule.basis x) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2))))
  have truncate {dec : DecidableEq (Option (Fin 3))} :
      ∑ x ∈ @boundedStrata (Option (Fin 3)) _ dec 0 n, f x =
      ∑ x ∈ @boundedStrata (Option (Fin 3)) _ (Classical.decEq _) 0 1, f x := by
    symm
    apply Finset.sum_subset
    · intro x hx
      exact (mem_boundedStrata ..).mpr
        (((@mem_boundedStrata _ _ (Classical.decEq _) 0 1 x).mp hx).trans hn)
    · intro x _ hx
      have high : StableArity.dimension 0 (Option (Fin 3)) < x.codimension := by
        norm_num only [StableArity.dimension, Fintype.card_option, Fintype.card_fin]
        exact lt_of_not_ge fun h ↦ hx ((@mem_boundedStrata _ _ (Classical.decEq _) 0 1 x).mpr h)
      unfold f
      rw [C.eq_zero_of_dimension_lt 0 _ main _ _ (V.map_basis_degree x) high,
        TensorProduct.zero_tmul, smul_zero]
  unfold separatingCut
  refine Eq.trans (Finset.sum_congr rfl (g := f) ?_) ?_
  · intro x _
    rw [Finset.sum_eq_single_of_mem t ht]
    · unfold t
      rw [hu]
      rfl
    · intro y _ hy
      have high : StableArity.dimension 0 (Option (Fin 2)) < y.codimension := by
        norm_num only [StableArity.dimension, Fintype.card_option, Fintype.card_fin]
        exact lt_of_not_ge fun h ↦ hy (Factors.eq_fundamental_of_codimension_zero _ y h)
      rw [C.eq_zero_of_dimension_lt 0 _ zero_option_fin_two _ _ (U.map_basis_degree y) high,
        TensorProduct.tmul_zero, smul_zero]
  · rw [truncate, GiventalFivePointFrame.sum_main f]
    unfold f
    rw [hv]

end AxiomaticGW.GKM.GiventalNovikovGraphAction

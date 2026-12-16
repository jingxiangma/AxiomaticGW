/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameCount
public import AxiomaticGW.GKM.GiventalFivePointTopFrameColumns

/-! # The top-degree graph frame on the five-point rational curve

The formal frame has 127 columns. It includes all forty decorations on
the three-point tails. Their vanishing after realization requires geometry
and is not part of the graph enumeration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopFrame

open TautologicalStratum

private theorem size : Fintype.card Index = 127 := by
  norm_num only [Index, Smooth, Decoration, Pair, Fintype.card_sum, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- The listed columns exhaust the canonical enumerator in codimension two. -/
theorem complete_frame : Finset.univ.image columns =
    (boundedStrata (Fin 5) 0 2).filter (fun x ↦ x.codimension = 2) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hi := columns_codimension i
    have hx := (mem_boundedStrata (Fin 5) 0 2 (columns i)).mpr hi.le
    exact Finset.mem_filter.mpr ⟨hx, hi⟩
  · rw [Finset.card_image_of_injective _ columns_injective, Finset.card_univ]
    exact count_le.trans_eq size.symm

/-- The number of formal top strata before imposing any cohomological relation. -/
theorem count :
    ((boundedStrata (Fin 5) 0 2).filter (fun x ↦ x.codimension = 2)).card = 127 := by
  rw [← complete_frame, Finset.card_image_of_injective _ columns_injective, Finset.card_univ]
  exact size

variable {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 0 (Fin 5) → A)

private theorem smooth_sum :
    ∑ i : Smooth, f (corolla i) =
      f (kappaGenerator 0 _ stable 2) + f (oneVertex 0 _ stable (Finsupp.single 1 2) 0) +
      (∑ i, f (kappaPsi i)) + (∑ i, f (psiSq i)) + ∑ p, f (doublePsi p) := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [← add_assoc]
  rfl

private theorem edge_sum :
    (∑ z : Pair × Decoration, f ((edge z.2).relabel (labels z.1))) =
      (∑ p, ∑ d, f (onMain p d)) + ∑ p, ∑ d, f (onTail p d) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_sum_type]
  rfl

/-- Sum arbitrary weights on the full labelled top frame, grouping the
two families of decorated bridges by the decorated component. -/
theorem sum_frame :
    ∑ x ∈ (@boundedStrata (Fin 5) _ (Classical.decEq _) 0 2).filter
      (fun x ↦ x.codimension = 2), f x =
      f (kappaGenerator 0 _ stable 2) + f (oneVertex 0 _ stable (Finsupp.single 1 2) 0) +
      (∑ i, f (kappaPsi i)) + (∑ i, f (psiSq i)) + (∑ p, f (doublePsi p)) +
      (∑ p, ∑ d, f (onMain p d)) + (∑ p, ∑ d, f (onTail p d)) +
      ∑ k, ∑ i, f (tree k i) := by
  have enum : @boundedStrata (Fin 5) _ (Classical.decEq _) 0 2 = boundedStrata (Fin 5) 0 2 :=
    congrArg (fun d ↦ @boundedStrata (Fin 5) _ d 0 2) (Subsingleton.elim _ _)
  rw [enum, ← complete_frame, Finset.sum_image (fun _ _ _ _ h ↦ columns_injective h),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ i : Smooth, f (corolla i)) +
    ((∑ z : Pair × Decoration, f ((edge z.2).relabel (labels z.1))) +
      ∑ t : Fin 5 × Fin 3, f (tree t.1 t.2)) = _
  rw [smooth_sum, edge_sum, Fintype.sum_prod_type (fun t : Fin 5 × Fin 3 ↦ f (tree t.1 t.2))]
  simp only [← add_assoc]

end AxiomaticGW.GKM.GiventalFivePointTopFrame

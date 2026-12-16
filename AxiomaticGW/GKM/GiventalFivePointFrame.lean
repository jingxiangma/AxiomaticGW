/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnitAssembly
public import AxiomaticGW.GKM.GiventalFivePointLabels

/-! # The rational five-point frame and its four-point component

The two frames retain all formal strata through codimension one, before
imposing geometric relations. The five-point bridges include the chosen
tail, the three nested splits and the six crossing splits.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointFrame
open TautologicalStratum GiventalDivisorUnit GiventalDivisorStrata GiventalFivePointLabels

private theorem sum_columns {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
    {A : Type*} [AddCommMonoid A] (s : StableArity 0 S) (δ : I → TautologicalStratum 0 S)
    (inj : Function.Injective δ) (edge : ∀ i, (δ i).edgeCount = 1)
    (codim : ∀ i, (δ i).codimension = 1)
    (count : (boundedStrata S 0 1).card = Fintype.card (Option S ⊕ I) + 1)
    (f : TautologicalStratum 0 S → A) :
    ∑ x ∈ @boundedStrata S _ (Classical.decEq _) 0 1, f x =
      f (fundamental 0 _ s) + f (kappaGenerator 0 _ s 1) +
      (∑ i, f (oneVertex 0 _ s 0 (Pi.single i 1))) + ∑ i, f (δ i) := by
  let col := Sum.elim (smoothShape s) δ
  have separate (a : Option S) (b : I) : smoothShape s a ≠ δ b := by
    have he : (smoothShape s a).edgeCount = 0 := by cases a <;> rfl
    intro h
    exact Nat.zero_ne_one (he.symm.trans ((congrArg edgeCount h).trans (edge b)))
  have injective : Function.Injective col := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (smoothShape_injective s h)
    · exact (separate a b h).elim
    · exact (separate b a h.symm).elim
    · exact congrArg Sum.inr (inj h)
  have deg (i) : (col i).codimension = 1 := by
    rcases i with (_ | a) | b
    · exact kappaGenerator_codimension 0 _ s 1
    · exact (codimension_eq_one_iff s _).mpr (.psi 0 s a)
    · exact codim b
  let t := fundamental 0 _ s
  have ht : t ∉ Finset.univ.image col := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact Nat.zero_ne_one ((fundamental_codimension ..).symm.trans
      ((congrArg codimension hi.symm).trans (deg i)))
  have frame : insert t (Finset.univ.image col) = boundedStrata S 0 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply (mem_boundedStrata ..).mpr
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact (fundamental_codimension ..).trans_le (Nat.zero_le _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (deg i).le
    · rw [count, Finset.card_insert_of_notMem ht, Finset.card_image_of_injective _ injective,
        Finset.card_univ]
  have enum : @boundedStrata S _ (Classical.decEq _) 0 1 = boundedStrata S 0 1 :=
    congrArg (fun d ↦ @boundedStrata S _ d 0 1) (Subsingleton.elim _ _)
  rw [enum, ← frame, Finset.sum_insert ht, Finset.sum_image (fun _ _ _ _ h ↦ injective h),
    Fintype.sum_sum_type, Fintype.sum_option]
  have leg (i : S) : col (.inl (some i)) = oneVertex 0 _ s 0 (Pi.single i 1) := by
    apply congrArg (oneVertex 0 _ s 0)
    funext j
    rw [Pi.single_apply]
  simp only [leg, ← add_assoc]
  rfl

private abbrev Split := Option (Fin 3 ⊕ Fin 3 × Fin 2)

private def boundary : Split → TautologicalStratum 0 Marks
  | none => tail
  | some (.inl i) => nested i
  | some (.inr (i, j)) => crossed i j

-- The candidate and decoration enumerators reduce to the semantic versions
-- before the kernel counts their labelled isomorphism classes.
set_option maxRecDepth 10000 in
private theorem counts :
    (boundedStrata Marks 0 1).card = 17 ∧ (boundedStrata (Option (Fin 3)) 0 1).card = 9 := by
  simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

/-- The seventeen labelled columns on the ambient rational curve, grouped by
their position relative to the chosen two-mark tail. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 0 Marks → A) :
    ∑ x ∈ @boundedStrata Marks _ (Classical.decEq _) 0 1, f x =
      f (fundamental 0 _ total) + f (kappaGenerator 0 _ total 1) +
      (∑ i : Fin 3, f (psi (.inl i))) + (∑ j : Fin 2, f (psi (.inr j))) +
      f tail + (∑ i, f (nested i)) + ∑ i, ∑ j, f (crossed i j) := by
  rw [sum_columns total boundary (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (counts.1.trans (by decide)) f, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [← add_assoc]
  rfl

/-- The nine columns on the four-point component. The cotangent at the
branch of the node is kept separate from the three old cotangents. -/
theorem sum_main {A : Type*} [AddCommMonoid A]
    (f : TautologicalStratum 0 (Option (Fin 3)) → A) :
    ∑ x ∈ @boundedStrata (Option (Fin 3)) _ (Classical.decEq _) 0 1, f x =
      f (fundamental 0 _ main) + f (kappaGenerator 0 _ main 1) +
      (∑ i, f (mainPsi (some i))) + f (mainPsi none) + ∑ i, f (inner i) := by
  rw [sum_columns main inner (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (counts.2.trans (by decide)) f, Fintype.sum_option, add_comm (f (mainPsi none)), ← add_assoc]

end AxiomaticGW.GKM.GiventalFivePointFrame

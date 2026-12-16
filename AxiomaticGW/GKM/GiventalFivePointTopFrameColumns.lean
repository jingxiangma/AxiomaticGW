/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels

/-! # Distinct top-degree columns for five rational markings

The component with two external marks determines a unique shorter arc.
We check the nine possible boundary decorations before distributing the
labels and use the external leg partition to separate different pairs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopFrame

open TautologicalStratum
open GiventalFivePointLabels (main)
open StableArity (zero_option_fin_two)

/-- Two kappa monomials, followed by κψ, a square, or two distinct cotangents. -/
abbrev Smooth := Option (Option (Fin 5 ⊕ Fin 5 ⊕ Pair))

/-- One decoration on the main or the attached component. -/
abbrev Decoration := Option (Option (Fin 3)) ⊕ Option (Option (Fin 2))

/-- Index of the full formal frame, stratified by the number of nodes. -/
abbrev Index := Smooth ⊕ Pair × Decoration ⊕ Fin 5 × Fin 3

/-- The twenty-two smooth degree-two columns. -/
def corolla : Smooth → TautologicalStratum 0 (Fin 5)
  | none => kappaGenerator 0 _ stable 2
  | some none => oneVertex 0 _ stable (Finsupp.single 1 2) 0
  | some (some (.inl i)) => kappaPsi i
  | some (some (.inr (.inl i))) => psiSq i
  | some (some (.inr (.inr p))) => doublePsi p

/-- The nine one-node decorations before distributing the five labels. -/
def edge : Decoration → TautologicalStratum 0 (Fin 3 ⊕ Fin 2)
  | .inl d => (decoration main d).separating (fundamental 0 _ zero_option_fin_two)
  | .inr d => (fundamental 0 _ main).separating (decoration zero_option_fin_two d)

/-- Send each index to its labelled geometric stratum. -/
def columns : Index → TautologicalStratum 0 (Fin 5)
  | .inl i => corolla i
  | .inr (.inl (p, d)) => (edge d).relabel (labels p)
  | .inr (.inr (k, i)) => tree k i

-- The finite vector gives a kernel-computable representative of each kappa power.
private theorem single_eq (j : ℕ+) (m : ℕ) :
    Finsupp.single j m = DecoratedStableGraph.kappaVector j.val
      (fun i ↦ if j = DecoratedStableGraph.kappaIndex j.val i then m else 0) := by
  have h : ∀ i : ℕ+, j.val < i.val → (Finsupp.single j m : ℕ+ →₀ ℕ) i = 0 := by
    intro i hi
    exact Finsupp.single_eq_of_ne (ne_of_gt hi)
  simpa only [Finsupp.single_apply] using (DecoratedStableGraph.kappaVector_truncate _ _ h).symm

private theorem corolla_info :
    Function.Injective corolla ∧ ∀ i, (corolla i).codimension = 2 ∧ (corolla i).edgeCount = 0 := by
  unfold Function.Injective corolla
  simp only [kappaGenerator, kappaPsi, single_eq]
  constructor <;> decide +kernel

private theorem edge_info :
    Function.Injective edge ∧ ∀ i, (edge i).codimension = 2 ∧ (edge i).edgeCount = 1 := by
  unfold Function.Injective edge decoration
  simp only [kappaGenerator, single_eq]
  decide +kernel

private theorem tree_info :
    Function.Injective (Function.uncurry tree) ∧
      ∀ k i, (tree k i).codimension = 2 ∧ (tree k i).edgeCount = 2 := by
  decide +kernel

private def pairKey (p : Pair) : ℕ :=
  legRelationKey (Equiv.refl (Fin 5)) (onMain p (some none))

private theorem edge_key (p : Pair) (d : Decoration) :
    legRelationKey (Equiv.refl (Fin 5)) ((edge d).relabel (labels p)) = pairKey p := by
  rcases d with (_ | i) | (_ | j) <;> rfl

private theorem edge_injective :
    Function.Injective (fun z : Pair × Decoration ↦ (edge z.2).relabel (labels z.1)) := by
  rintro ⟨p, d⟩ ⟨q, e⟩ h
  have key := congrArg (legRelationKey (Equiv.refl (Fin 5))) h
  dsimp only at key h
  rw [edge_key, edge_key] at key
  obtain rfl := (by decide +kernel : Function.Injective pairKey) key
  have undo := congrArg (fun x ↦ x.relabel (labels p).symm) h
  rw [relabel_trans, relabel_trans, Equiv.self_trans_symm, relabel_refl, relabel_refl] at undo
  exact congrArg (Prod.mk p) (edge_info.1 undo)

/-- The geometric columns have codimension two, including every
formal decoration on a three-pointed tail. -/
theorem columns_codimension (j : Index) : (columns j).codimension = 2 := by
  rcases j with i | (⟨p, d⟩ | ⟨k, i⟩)
  · exact (corolla_info.2 i).1
  · rw [columns, relabel_codimension, (edge_info.2 d).1]
  · exact (tree_info.2 k i).1

/-- The node count distinguishes the three sectors. Within each sector the
labelled graph and its decorations recover the entire index. -/
theorem columns_injective : Function.Injective columns := by
  have he (p : Pair) (d : Decoration) : ((edge d).relabel (labels p)).edgeCount = 1 := by
    rcases d with (_ | i) | (_ | j) <;> rfl
  rintro (a | (⟨p,d⟩ | ⟨k,i⟩)) (b | (⟨q,e⟩ | ⟨l,j⟩)) h
  all_goals
    have side := congrArg edgeCount h
    norm_num only [columns, (corolla_info.2 _).2, he, (tree_info.2 _ _).2] at side
  · exact congrArg Sum.inl (corolla_info.1 h)
  · exact congrArg (Sum.inr ∘ Sum.inl) (edge_injective (a₁ := (p,d)) (a₂ := (q,e)) h)
  · exact congrArg (Sum.inr ∘ Sum.inr) (tree_info.1 (a₁ := (k,i)) (a₂ := (l,j)) h)

end AxiomaticGW.GKM.GiventalFivePointTopFrame

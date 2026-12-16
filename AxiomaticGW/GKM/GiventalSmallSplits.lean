/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Combinatorics.StableArity

/-! # Ordered separating boundaries through dimension two -/

public section
namespace AxiomaticGW.GKM.GiventalSmallSplits

/-- The ambient curve is rational with four or five markings, or elliptic
with two markings. The counts on each side exclude the node flag. -/
theorem cases_of_dimension_le_two {l r : ℕ} {S U : Type} [Fintype S] [Fintype U]
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2) :
    (l = 0 ∧ r = 0 ∧ Fintype.card S = 2 ∧ Fintype.card U = 2) ∨
    (l = 0 ∧ r = 0 ∧ Fintype.card S = 3 ∧ Fintype.card U = 2) ∨
    (l = 0 ∧ r = 0 ∧ Fintype.card S = 2 ∧ Fintype.card U = 3) ∨
    (l = 1 ∧ r = 0 ∧ Fintype.card S = 0 ∧ Fintype.card U = 2) ∨
    (l = 0 ∧ r = 1 ∧ Fintype.card S = 2 ∧ Fintype.card U = 0) := by
  simp only [StableArity, Fintype.card_option] at s t
  simp only [StableArity.dimension, Fintype.card_sum] at hd
  by_cases hl : l = 0
  · by_cases hr : r = 0
    · simp only [hl, hr, true_and, Nat.zero_ne_one, false_and, or_false]
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

end AxiomaticGW.GKM.GiventalSmallSplits

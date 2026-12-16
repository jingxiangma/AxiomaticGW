/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedRay

/-! # Restricting the cubic color sum to the exceptional wall

The one- and two-vertex contractions repeat their final color in the unused
slots. Only colors of actual vertices impose support conditions.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedWallColors

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedRay (Wall)
open HirzebruchTwoMarkedContraction (colorSum)

private theorem sum_wall (f : Fin 4 → Coefficient) (g : Fin 2 → Coefficient)
    (hf : ∀ i, ¬ Wall i → f i = 0) (hg : ∀ i, f (![1, 3] i) = g i) :
    ∑ i, f i = ∑ i, g i := by
  have h₀ : ¬ Wall 0 := by unfold Wall; decide
  have h₂ : ¬ Wall 2 := by unfold Wall; decide
  rw [Fin.sum_univ_four, Fin.sum_univ_two, hf 0 h₀, hf 2 h₂, zero_add, add_zero,
    ← hg 0, ← hg 1]
  rfl

/-- A supported contraction sums over the two wall colors, in fixed-point
order, without a multiplicity from unused arguments. -/
theorem restrict (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (f : Fin 4 → Fin 4 → Fin 4 → Coefficient)
    (hf : ∀ i j k, ¬ (Wall i ∧ (1 < n → Wall j) ∧ (2 < n → Wall k)) → f i j k = 0) :
    colorSum n f =
      colorSum n (fun i j k : Fin 2 ↦ f (![1, 3] i) (![1, 3] j) (![1, 3] k)) := by
  rcases hn with rfl | rfl | rfl
  · rw [colorSum, colorSum, if_pos rfl, if_pos rfl]
    apply sum_wall
    · exact fun i hi ↦ hf i i i (fun h ↦ hi h.1)
    · exact fun _ ↦ rfl
  · simp only [colorSum, Nat.reduceEqDiff, ↓reduceIte]
    apply sum_wall
    · intro i hi
      exact Finset.sum_eq_zero fun j _ ↦ hf i j j (fun h ↦ hi h.1)
    intro i
    apply sum_wall
    · exact fun j hj ↦ hf _ j j (fun h ↦ hj (h.2.1 (by decide)))
    · exact fun _ ↦ rfl
  · simp only [colorSum, Nat.reduceEqDiff, ↓reduceIte]
    apply sum_wall
    · intro i hi
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
        hf i j k (fun h ↦ hi h.1)
    intro i
    apply sum_wall
    · intro j hj
      exact Finset.sum_eq_zero fun k _ ↦ hf _ j k (fun h ↦ hj (h.2.1 (by decide)))
    intro j
    apply sum_wall
    · exact fun k hk ↦ hf _ _ k (fun h ↦ hk (h.2.2 (by decide)))
    · exact fun _ ↦ rfl

end AxiomaticGW.GKM.HirzebruchTwoMarkedWallColors

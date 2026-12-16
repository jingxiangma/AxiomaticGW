/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairReduction

/-! # Ordinary two-point ancestor tests at the exceptional generator

The independent ancestor evaluator is applied to all six labelled
cotangent profiles on the two-marked curve. At each profile the two
input states are kept in their original order.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

local notation "ε" => (![1, 0] : SurfaceTarget.Curve SurfaceTarget.hirzebruchOne)

/-- The unit and the exceptional divisor are the only contributing states.
The index n is the total power on the stabilized curve. -/
def firstValue (n : ℕ) (j l : Fin 4) : ℚ :=
  if n = 1 ∧ j = 2 ∧ l = 2 then -2/24
  else if n = 2 ∧ (j = 0 ∧ l = 2 ∨ j = 2 ∧ l = 0) then 1/24 else 0

/-- The 96 ancestor keys give the claimed ordinary coefficients directly. -/
theorem first_ordinary (r s : ℕ) (hrs : r + s ≤ 2) (j l : Fin 4) :
    ordinaryMoment ε r s j l = firstValue (r + s) j l := by
  obtain h | h | h | h | h | h :
      (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) ∨
      (r = 2 ∧ s = 0) ∨ (r = 1 ∧ s = 1) ∨ (r = 0 ∧ s = 2) := by omega
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals fin_cases j <;> fin_cases l <;> decide +kernel

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSymmetry

/-! # One-marked automorphism denominators in class 2E on F₁

Use the same vertex and edge permutation test as for two markings.
The incidence records now have a single marked vertex. Marking a leaf
breaks its interchange with the other leaf of the star.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked

open TwoMarked (graphSymmetries symmetryOf)

/-- The denominator computed from the one-marked support at the given address. -/
def symmetry (r : Bool) (i : Fin 8) : ℕ := symmetryOf (incidence r i)

/-- First the eight forward incidences, then the eight reversed ones. -/
theorem incidence_at (r : Bool) (i : Fin 8) :
    enumerate[(if r then 8 else 0) + i.val]? = some (incidence r i) := by
  cases r <;> fin_cases i <;> rfl

/-- The denominator at each list position equals the one at its ordered address. -/
theorem enumerate_symmetry (r : Bool) (i : Fin 8) :
    (enumerate.map symmetryOf)[(if r then 8 else 0) + i.val]? = some (symmetry r i) := by
  rw [List.getElem?_map, incidence_at]
  rfl

/-- Only the unmarked pair of leaves and the two parallel edges admit a swap.
Only the first two slots have a cover of degree two. -/
theorem symmetry_factors (r : Bool) (i : Fin 8) :
    (graphSymmetries (incidence r i)).card = (if i = 5 ∨ i = 7 then 2 else 1) ∧
    ((incidence r i).2.map (·.2.2)).prod = (if i.val < 2 then 2 else 1) := by
  revert r i
  decide +kernel

/-- Full graph and deck denominators for the sixteen one-marked supports. -/
theorem symmetry_eq (r : Bool) (i : Fin 8) :
    symmetry r i = if i.val < 2 ∨ i = 5 ∨ i = 7 then 2 else 1 := by
  rw [symmetry, symmetryOf, (symmetry_factors r i).1, (symmetry_factors r i).2]
  revert i
  decide +kernel

end AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs.Square188
public import AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs.Square189
public import AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs.Square219
public import AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs.Square220

/-! # Both hyperplane markings on 3E and 4E

The calibration column for H vanishes on every positive exceptional tail.
This leaves four distinct pulled squares for the seven ordered requests.
The first term of each square is the correction from forgetting a marking.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior.HyperplanePairs
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)

/-- All cuts vanish for a hyperplane insertion on a class of plane degree zero.
The continuation can include the full transfer at the other marking. -/
theorem no_cut (s : Fin 2)
    (next : X.Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
      RationalTerms (SurfaceAncestorKey X))
    (n : ℕ) (c : X.Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X)
    (hc : X.planeDegree c = 0) (ha : a s = .hyperplane) :
    tailsAt s next n c e a = 0 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [tailsAt, ih, zero_add]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [X.positiveTailSplittings_eq] at ht
    have hs := ((X.effective.mem_positiveTailSplittings t.1 t.2 c).mp ht).1
    rw [← hs, map_add] at hc
    have h := (Nat.add_eq_zero_iff.mp hc).2
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [F1HigherExceptionalHyperplane.calibration_zero n t.2 h i _ (Or.inl ha),
      RationalTerms.scale, if_pos rfl]

/-- Ordered indices. The two occurrences are interchangeable only in the ancestor. -/
def row : Fin 7 → Fin 239 := ![188, 189, 190, 219, 220, 221, 222]

private def root : Fin 4 → Fin 239 := ![188, 189, 219, 220]

private def slot : Fin 7 → Fin 4 := ![0, 1, 0, 2, 3, 3, 2]

private theorem frame (j : Fin 7) :
    X.planeDegree (curve (row j)) = 0 ∧
      (first (row j)).label = .hyperplane ∧ (second (row j)).label = .hyperplane ∧
      leading (row j) = leading (root (slot j)) := by
  fin_cases j <;> decide +kernel

theorem correction_zero (j : Fin 7) : properTails (row j) = 0 := by
  obtain ⟨hc, ha, hb, _⟩ := frame j
  unfold properTails
  dsimp only
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add 0)
  · exact no_cut 1 _ _ _ _ _ hc hb
  · exact no_cut 0 _ _ _ _ _ hc ha

private theorem main_zero (k : Fin 4) : ordinary (leading (root k)) = 0 := by
  fin_cases k
  · exact Square188.checked
  · exact Square189.checked
  · exact Square219.checked
  · exact Square220.checked

/-- Reconstruct the ordered two-hyperplane descendants without a new support hypothesis. -/
theorem accepted (j : Fin 7) : CheckedDescendant 0 (requests (row j)) 0 := by
  let i := row j
  have hm : queryValue? 0 (requests i) =
      some (RationalTerms.eval ordinary (pairMixed (curve i) (first i) (second i))) :=
    queryValueWith?_pair (X := X) F1PlaneLine.value (curve i) (first i) (second i)
  have hl : ordinary (leading i) = 0 :=
    (congrArg ordinary (frame j).2.2.2).trans (main_zero _)
  have ht : properTails i = 0 := correction_zero j
  apply CheckedDescendant.mixed
  rw [hm, transfer, ht, add_zero, RationalTerms.eval_term, Multiset.map_singleton,
    Multiset.prod_singleton, map_one, one_mul, hl]

end AxiomaticGW.GKM.F1Interior.HyperplanePairs

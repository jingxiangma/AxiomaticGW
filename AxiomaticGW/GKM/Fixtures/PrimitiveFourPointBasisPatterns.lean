/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointBasis
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Equal restriction differences in primitive four-point graph degrees

A row of the toric basis may contribute zero at an edge, or give the same difference as
another basis state. Replacing each input by a representative of its difference class
allows one polynomial replay for each distinct combination of edge contributions.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPointBasisPatterns
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration PrimitiveFourPoint
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

/-- The unit represents a zero difference on every edge. -/
def representative : (X : SurfaceTarget) → Fin 3 → Index X → Index X
  | .plane => !![0,1,2; 0,1,0; 0,1,2]
  | .hirzebruchOne => !![0,0,2,0; 0,1,1,3; 0,1,1,0]
  | .blowupTwo => !![0,0,2,0,0; 0,0,0,3,0; 0,1,1,1,0]

def difference (X : SurfaceTarget) (t : Fin 3) (i : Index X) : Coefficient :=
  ((presentation X).pairs t).diff ((request X).restrictions.col i)

private theorem differences (X : SurfaceTarget) (t : Fin 3) (i : Index X) :
    difference X t (representative X t i) = difference X t i ∧ difference X t 0 = 0 := by
  cases X <;> fin_cases t <;> fin_cases i <;>
    simp +decide [representative, difference, FirstOrderFixedPoints.Pair.diff,
      presentation, request,
      PlaneQuantumPairs.presentation, PlaneQuantumPairs.pairs, SurfaceFrames.Plane.request,
      BlowupQuantumIdempotents.OneBlowup.presentation, BlowupQuantumIdempotents.OneBlowup.pairs,
      SurfaceFrames.OneBlowup.request, BlowupQuantumIdempotents.TwoBlowups.presentation,
      BlowupQuantumIdempotents.TwoBlowups.pairs, SurfaceFrames.TwoBlowups.request, Matrix.col_apply,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- Support of the three cleared weights in each primitive curve direction. -/
def active : (X : SurfaceTarget) → Direction X → Fin 3 → Bool
  | .plane, _, _ => true
  | .hirzebruchOne, d, t => decide ((d = 0) ↔ (t = 0))
  | .blowupTwo, d, t => decide (d = t)

private theorem inactive (X : SurfaceTarget) (d : Direction X) (t : Fin 3)
    (h : active X d t = false) : scaledWeight X d t = 0 := by
  cases X <;> fin_cases d <;> fin_cases t <;>
    simp_all +decide [scaledWeight, Matrix.cons_val_two]

def signature (X : SurfaceTarget) (d : Direction X) (v : Fin 4 → Index X)
    (t : Fin 3) : Option (Fin 4 → Index X) :=
  if active X d t ∧ ∀ n, representative X t (v n) ≠ 0 then
    some (fun n ↦ representative X t (v n)) else none

private theorem term (X : SurfaceTarget) (d : Direction X) (v : Fin 4 → Index X) (t : Fin 3) :
    (signature X d v t).elim 0 (fun f ↦ scaledWeight X d t * ∏ n, difference X t (f n)) =
      scaledWeight X d t * ∏ n, difference X t (v n) := by
  rw [signature]
  split
  · simp only [Option.elim_some, (differences X t _).1]
  · rename_i h
    rw [Option.elim_none]
    by_cases ha : active X d t = true
    · obtain ⟨n, hn⟩ := not_forall.mp (fun hall ↦ h ⟨ha, hall⟩)
      have hz : difference X t (v n) = 0 := by
        rw [← (differences X t (v n)).1, not_ne_iff.mp hn, (differences X t 0).2]
      rw [Finset.prod_eq_zero (Finset.mem_univ n) hz, mul_zero]
    · rw [inactive X d t (Bool.eq_false_iff.mpr ha), zero_mul]

/-- All four labels of each active edge determine the normalized graph degree. -/
theorem degree_eq (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
    {v w : Fin 4 → Index X} (h : signature X d v = signature X d w) :
    degree X d u (fun n ↦ (request X).restrictions.col (v n)) =
      degree X d u (fun n ↦ (request X).restrictions.col (w n)) := by
  apply (basis_cross X d u v _).mpr
  rw [← (basis_cross X d u w _).mp rfl]
  apply Finset.sum_congr rfl
  intro t _
  exact (term X d v t).symm.trans ((congrArg (fun s : Option (Fin 4 → Index X) ↦
    s.elim 0 (fun f ↦ scaledWeight X d t * ∏ n, difference X t (f n))) (congrFun h t)).trans
    (term X d w t))

/-- Clear the printed regular denominator alongside the spectral denominator. Equivalent
regular representatives can then be compared by polynomial arithmetic alone. -/
theorem cross_fraction (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
    (v : Fin 4 → Index X) (num den : Polynomial) (hden : atZero den ≠ 0) :
    degree X d u (fun k ↦ (request X).restrictions.col (v k)) = embed num / embed den ↔
      (∑ t, scaledWeight X d t * ∏ k, difference X t (v k)) * embed den =
        denominator X d * embed num := by
  rw [basis_cross, ← mul_div_assoc, eq_div_iff (embed_ne_zero_of_atZero den hden)]
  rfl

/-- Permuting the labels of a sorted state tuple transports its checked degree. -/
theorem ordered_of_sorted (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
    {N : ℕ} (states : Fin N → Fin 4 → Index X) (value : Fin N → Coefficient)
    (cover : ∀ a b c e : Index X, a ≤ b → b ≤ c → c ≤ e → ∃ i, states i = ![a, b, c, e])
    (checked : ∀ i, degree X d u (fun n ↦ (request X).restrictions.col (states i n)) = value i)
    (v : Fin 4 → Index X) : ∃ i, states i = v ∘ Tuple.sort v ∧
      degree X d u (fun n ↦ (request X).restrictions.col (v n)) = value i := by
  let w := v ∘ Tuple.sort v
  have hm : Monotone w := Tuple.monotone_sort v
  obtain ⟨i, hi⟩ := cover (w 0) (w 1) (w 2) (w 3)
    (hm (show (0 : Fin 4) ≤ 1 by decide)) (hm (show (1 : Fin 4) ≤ 2 by decide))
    (hm (show (2 : Fin 4) ≤ 3 by decide))
  have hw : states i = w := by rw [hi]; funext k; fin_cases k <;> rfl
  refine ⟨i, hw, ?_⟩
  rw [← checked i, hw]
  exact (degree_relabel X d u (fun n ↦ (request X).restrictions.col (v n)) (Tuple.sort v)).symm

end
end AxiomaticGW.GKM.PrimitiveFourPointBasisPatterns

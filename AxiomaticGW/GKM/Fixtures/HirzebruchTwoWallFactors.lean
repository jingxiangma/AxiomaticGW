/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.ExceptionalCoverFactors

/-! # Exceptional cover factors in both orientations of the F₁ wall

The table orients the exceptional edge from image 1 to image 3.
Reversing a cover switches the normal weights and reverses the
interior factors in the obstruction product. Deck and graph orders
are accounted for separately by the localization denominator.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients
open CurveConventionCertificate (character edgeWeight)
open CurveReplay.OneBlowup (tables)

/-- The exceptional edge factor at the given cover degree. Degree zero
is excluded from the positive-cover inventory and receives value zero. -/
def wallFactor (d : ℕ) : Coefficient :=
  if h : d > 0 then ExceptionalCoverFactors.atEdge tables 2 ⟨d, h⟩ else 0

/-- The two choices of tangent and transverse character at the distinguished end. -/
theorem wall_characters (r : Bool) :
    let e := tables.edges 2
    (wallWeight r : Coefficient) = (if r then -character e.weight else character e.weight) ∧
    transverse r = (if r then character (edgeWeight tables e.target e.normalTarget)
      else character (edgeWeight tables e.source e.normalSource)) := by
  have hw : character (tables.edges 2).weight = x - y := by
    change ((1 : ℤ) : Coefficient) * x + ((-1 : ℤ) : Coefficient) * y = x - y
    push_cast
    ring
  have hn : character (edgeWeight tables (tables.edges 2).source (tables.edges 2).normalSource) =
      y := by
    change ((0 : ℤ) : Coefficient) * x + ((1 : ℤ) : Coefficient) * y = y
    rw [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]
  cases r <;> simp only [wallWeight, transverse, Units.val_mk0, Bool.false_eq_true,
    ↓reduceIte, (ExceptionalCoverFactors.opposite_normal 0).1, hw, hn,
    neg_sub, add_sub_cancel, true_and]

/-- At any positive degree either orientation recovers the pinned obstruction product. -/
theorem wallFactor_eq (r : Bool) (d : ℕ) (hd : d > 0) :
    wallFactor d = ExceptionalCoverFactors.factor ⟨d, hd⟩ (wallWeight r) (transverse r) := by
  rw [wallFactor, dif_pos hd, ExceptionalCoverFactors.atEdge,
    (wall_characters r).1, (wall_characters r).2]
  cases r
  · rfl
  · simp only [↓reduceIte, (ExceptionalCoverFactors.opposite_normal 0).1,
      ExceptionalCoverFactors.reverse]

/-- A simple cover has no interior normal weight. -/
theorem wallFactor_one (r : Bool) :
    wallFactor 1 = -1 / (wallWeight r : Coefficient)^2 := by
  rw [wallFactor_eq r 1 (by decide)]
  norm_num [ExceptionalCoverFactors.factor, ExceptionalCoverFactors.normal]
  exact Finset.prod_of_isEmpty (ι := Fin 0) _

/-- A double cover contributes the midpoint normal weight exactly once. -/
theorem wallFactor_two (r : Bool) :
    wallFactor 2 = 4 * (transverse r + (wallWeight r : Coefficient)/2) /
      (wallWeight r : Coefficient)^4 := by
  rw [wallFactor_eq r 2 (by decide)]
  norm_num [ExceptionalCoverFactors.factor, ExceptionalCoverFactors.normal, Nat.factorial,
    Fin.prod_univ_one]
  field_simp [Units.ne_zero (wallWeight r)]
  ring

/-- Nonvanishing of the normal at the distinguished endpoint. -/
theorem transverse_ne (r : Bool) : transverse r ≠ 0 := by
  cases r
  · exact y_ne_zero
  · exact x_ne_zero

/-- Nonvanishing of the normal at the opposite endpoint. -/
theorem wall_total_ne (r : Bool) : (wallWeight r : Coefficient) + transverse r ≠ 0 := by
  cases r <;> simp only [wallWeight, Units.val_mk0, transverse, sub_add_cancel]
  · exact x_ne_zero
  · exact y_ne_zero

end AxiomaticGW.GKM.HirzebruchTwoWindow

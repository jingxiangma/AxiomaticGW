/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllPrimitive

/-! # Recursion for the double exceptional tail

Match the first three orders in the native basis. In fixed coordinates
the two-point difference equation has a commutator with the tangent
sum and a product of primitive operators from the interior split E + E.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "M" => Matrix (Fin 4) (Fin 4) Coefficient
local notation "Π₀" => StateSpaceCertificate.Request.restrictions (request X)
local notation "Λ" => Matrix.diagonal (StateSpaceCertificate.Request.euler (request X))
local notation "Δ" => Matrix.diagonal (StateSpaceCertificate.Request.tangentSum (request X))

open PrimitiveEllipticAllPowers (fixedMatrix column)

private theorem toric_wall (l r s t : Coefficient) :
    CalibrationSpectrum.pull Π₀ (wallBlock l r s t) =
      !![l+r+(s+t), 0, l*y+r*x+(s*y+t*x), 0;
        0, 0, 0, 0;
        y*(l+r)+x*(s+t), 0, y*(l*y+r*x)+x*(s*y+t*x), 0;
        0, 0, 0, 0] := by
  funext i j
  rw [pull_wall]
  have h₁ : Π₀ 1 = ![1, 0, y, 0] := rfl
  have h₃ : Π₀ 3 = ![1, 0, x, 0] := rfl
  rw [h₁, h₃]
  fin_cases i <;> fin_cases j <;> simp +decide [Matrix.cons_val_two]

set_option maxHeartbeats 700000 in
-- Clear the wall denominators in all nonzero entries for two successive orders.
/-- The fixed formula recovers every entry of the held lower-index matrices. -/
theorem doubleToric_native (k : Fin 3) : doubleToric k.val = doublePaired k := by
  fin_cases k
  · change doubleToric 0 = doublePaired 0
    rw [doubleToric, doubleFixed, CalibrationSpectrum.pull, Matrix.mul_zero, Matrix.zero_mul,
      double_entries.1]
  · change doubleToric 1 = doublePaired 1
    have h : doublePaired 1 = !![0,0,0,0; 0,0,0,0; 0,0,-1/2,0; 0,0,0,0] := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, doubleToric, doubleFixed, toric_wall]
    simp only [sameWeight, oppositeWeight, if_true]
    funext i j
    rw [show y-x = -(x-y) by ring]
    fin_cases i <;> fin_cases j <;>
      simp +decide only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, of_apply, cons_val',
        cons_val, cons_val_fin_one, cons_val_zero, cons_val_one] <;>
      field_simp [x_sub_y_ne_zero] <;> ring
  · change doubleToric 2 = doublePaired 2
    have h : doublePaired 2 = !![0,0,1/4,0; 0,0,0,0; -3/4,0,0,0; 0,0,0,0] := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, doubleToric, doubleFixed, toric_wall]
    simp only [sameWeight, oppositeWeight, Nat.reduceEqDiff, if_false, add_zero]
    funext i j
    rw [show y-x = -(x-y) by ring]
    fin_cases i <;> fin_cases j <;>
      simp +decide only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, of_apply, cons_val',
        cons_val, cons_val_fin_one, cons_val_zero, cons_val_one] <;>
      field_simp [x_sub_y_ne_zero] <;> ring

/-- The all-order extension agrees with the archived calibration through
order three, including at both primitive curves. -/
theorem allCalibration_eq (k : ℕ) (hk : k ≤ 3) (b : (X).Curve) :
    allCalibration k b = calibration k b := by
  cases k with
  | zero => rfl
  | succ n =>
    have hn : n < 3 := by omega
    rw [allCalibration, calibration, dif_pos hn, doubleOperator,
      show doubleToric n = doublePaired ⟨n, hn⟩ from doubleToric_native ⟨n, hn⟩, double_raise]

private theorem block_two (l r s t : Coefficient) :
    (2 : Coefficient) • wallBlock l r s t = wallBlock (2*l) (2*r) (2*s) (2*t) := by
  funext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp +decide [wallBlock, Matrix.cons_val_two]

private theorem block_step (l r s t u v d e : Coefficient) :
    Δ * wallBlock l r s t - wallBlock l r s t * Δ +
      fixedMatrix X 0 0 * Λ * wallBlock u v d e =
      wallBlock (y/(x-y)*u + x/(x-y)*d) ((x-y)*r + y/(x-y)*v + x/(x-y)*e)
        ((y-x)*s - y/(x-y)*u - x/(x-y)*d) (-y/(x-y)*v - x/(x-y)*e) := by
  rw [primitive_fixed_zero]
  funext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.mul_apply, Fin.sum_univ_four]
  have ht : (request X).tangentSum = ![x-2*y,x,y-2*x,y] := rfl
  have he : (request X).euler = ![(x-y)*(-y),(x-y)*y,(-x)*(y-x),x*(y-x)] := rfl
  simp only [Matrix.mul_diagonal, ht, he]
  fin_cases i <;> fin_cases j <;> simp +decide [wallBlock, Matrix.cons_val_two,
    Matrix.cons_val_three] <;> field_simp [x_sub_y_ne_zero] <;> ring


private theorem diagonal_step (n : ℕ) (w t : Coefficient) (hw : w ≠ 0) :
    2 * sameWeight (n+2) w t = (t+w)/w * ((-w)^(n+1) * (-1/w^2)) := by
  simp only [sameWeight, Nat.reduceEqDiff, if_false, add_zero, pow_succ (-w) (n+1)]
  field_simp

private theorem opposite_step (n : ℕ) (w t : Coefficient) (hw : w ≠ 0) :
    2 * oppositeWeight (n+2) w t =
      w * oppositeWeight (n+1) w t + t/w * (w^(n+1) * (-1/w^2)) := by
  rw [oppositeWeight, oppositeWeight, pow_succ w (n+1), pow_succ (w/2) (n+1)]
  field_simp
  ring

/-- Difference equation before raising. The last product joins the two
exceptional tails and remains present even when the double primary is zero. -/
theorem fixed_recurrence (n : ℕ) :
    (2 : Coefficient) • doubleFixed (n+1) = Δ * doubleFixed n - doubleFixed n * Δ +
      fixedMatrix X 0 0 * Λ * fixedMatrix X 0 n := by
  cases n with
  | zero =>
    have hz : doubleFixed 0 = wallBlock 0 0 0 0 := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    have step := block_step 0 0 0 0 (1/(x-y)^2) (-1/(x-y)^2) (-1/(x-y)^2) (1/(x-y)^2)
    rw [← primitive_fixed_zero] at step
    rw [hz, step, doubleFixed, block_two]
    simp only [sameWeight, oppositeWeight, if_true]
    rw [show y-x = -(x-y) by ring]
    congr 1 <;> field_simp [x_sub_y_ne_zero] <;> ring
  | succ n =>
    rw [doubleFixed, doubleFixed, primitive_fixed_positive (n+1) (by omega), block_step,
      block_two, diagonal_step _ _ _ x_sub_y_ne_zero, diagonal_step _ _ _ y_sub_x_ne_zero,
      opposite_step _ _ _ x_sub_y_ne_zero, opposite_step _ _ _ y_sub_x_ne_zero]
    rw [show y-x = -(x-y) by ring]
    congr 1 <;> field_simp [x_sub_y_ne_zero] <;> ring

/-- Raised exceptional operator in the same toric frame as the double cover. -/
def exceptionalOperator (n : ℕ) : M := Matrix.of fun i j ↦ column X 0 n j i

private theorem exceptional_restrict (n : ℕ) :
    Π₀ * exceptionalOperator n = Λ * fixedMatrix X 0 n * Π₀ := by
  funext i j
  exact congrFun (PrimitiveEllipticAllPowers.restrict_column X 0 n j) i

private theorem conjugate_product {A B A' B' : M}
    (hA : Π₀ * A = A' * Π₀) (hB : Π₀ * B = B' * Π₀) : Π₀ * (A * B) = A' * B' * Π₀ := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

/-- The anticanonical commutator and the interior E + E product in the
ordered toric basis. The left factor carries the primary. -/
theorem double_recurrence (n : ℕ) :
    (2 : Coefficient) • doubleOperator (n+1) =
      cup X * doubleOperator n - doubleOperator n * cup X +
        exceptionalOperator 0 * exceptionalOperator n := by
  have commute : Λ * Δ = Δ * Λ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hD : Π₀ * cup X = Δ * Π₀ := (cup_restrict X).1
  have hv : (tables X).inverse * Π₀ = 1 := by
    rw [← (accepted X).restrictions_eq, (accepted X).inverse_restrictions]
  have h : Π₀ * ((2 : Coefficient) • doubleOperator (n+1)) =
      Π₀ * (cup X * doubleOperator n - doubleOperator n * cup X +
        exceptionalOperator 0 * exceptionalOperator n) := by
    rw [Matrix.mul_smul, restrict_double, ← Matrix.smul_mul, ← Matrix.mul_smul,
      fixed_recurrence, mul_add, mul_sub, add_mul, sub_mul, mul_add, mul_sub,
      conjugate_product hD (restrict_double n), conjugate_product (restrict_double n) hD,
      conjugate_product (exceptional_restrict 0) (exceptional_restrict n)]
    simp only [← Matrix.mul_assoc, commute]
  simpa only [← Matrix.mul_assoc, hv, one_mul] using
    congrArg (fun A ↦ (tables X).inverse * A) h

end AxiomaticGW.GKM.HirzebruchTwoWindow

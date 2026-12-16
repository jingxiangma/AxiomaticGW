/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllPrimitive
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan

/-! # Attaching operators in the two orientations of the exceptional wall

Keep the signed tangent at the node and evaluate the raised columns at both
endpoints, including the diagonal collision at order one of the old mark.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "State" => Fin 4 → Coefficient
local notation "res" => StateSpaceCertificate.Request.restrictions (request X)

open SmallQuantumGeneratorComparison (generator)

/-- Euler-normalized edge for a primitive exceptional attachment. -/
def edgeScale (w t : Coefficient) : Coefficient := w*t * (-1/w^2)

/-- Attach one edge with original cotangent power n. The diagonal point
contributes only at zero power. -/
def raisedOne (w t a b : Coefficient) (n : ℕ) : Coefficient :=
  edgeScale w t * (w^n * b - 0^n * a)

/-- A double cover or two primitive edges attached at the same node. -/
def raisedTwo (w t a b : Coefficient) (n : ℕ) : Coefficient :=
  if n = 0 then 0 else w*t * (oppositeWeight n w t * b + sameWeight n w t * a)

/-- The primitive calibration is supported on the exceptional wall even for
a general state. Its two endpoint values use opposite tangents. -/
theorem raisedOne_eq (u : State) (n : ℕ) :
    let A := res *ᵥ u
    res *ᵥ allCalibration (n+1) ε u =
      ![0, raisedOne (x-y) y (A 1) (A 3) n, 0, raisedOne (y-x) x (A 3) (A 1) n] := by
  have h : generator X 0 = ε := by decide +kernel
  rw [← h, allCalibration_generator, primitive_restrict]
  by_cases hn : n = 0
  · subst n
    rw [primitive_fixed_zero, restrict_wall]
    simp only [raisedOne, edgeScale, pow_zero]
    funext i
    fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring
  rw [primitive_fixed_positive n (Nat.pos_of_ne_zero hn), restrict_wall]
  simp only [raisedOne, edgeScale, zero_pow hn, zero_mul, sub_zero, add_zero]
  funext i
  fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero]
  ring

/-- Raise the full old power n on the composite class. -/
theorem raisedTwo_eq (u : State) (n : ℕ) :
    let A := res *ᵥ u
    res *ᵥ allCalibration (n+1) β u =
      ![0, raisedTwo (x-y) y (A 1) (A 3) n, 0, raisedTwo (y-x) x (A 3) (A 1) n] := by
  rw [allCalibration, if_pos rfl, mulVecLin_apply, mulVec_mulVec, restrict_double,
    ← mulVec_mulVec]
  cases n with
  | zero =>
    simp only [doubleFixed, Matrix.mul_zero, zero_mulVec, raisedTwo, if_true]
    funext i
    fin_cases i <;> rfl
  | succ n =>
    rw [doubleFixed, restrict_wall]
    simp only [raisedTwo, Nat.succ_ne_zero, if_false]


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

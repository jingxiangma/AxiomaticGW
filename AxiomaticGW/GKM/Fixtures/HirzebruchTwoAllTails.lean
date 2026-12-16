/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTails

/-! # The two-point calibration at every order on the exceptional double

The attaching node is the row and the descending insertion is the column.
For positive powers the surviving moving tips give a double-cover term
and two chain terms in each orientation. At power one there is also a
collision on a four-pointed rational center. The formulas below specify
a candidate over the two-character field. They agree with the three held
orders. Interpreting them as virtual localization requires geometric input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "M" => Matrix (Fin 4) (Fin 4) Coefficient
local notation "Λ" => Matrix.diagonal (StateSpaceCertificate.Request.euler (request X))

/-- Matrix supported at the two endpoints of the exceptional wall. -/
def wallBlock (ll lr rl rr : Coefficient) : M :=
  !![0,0,0,0; 0,ll,0,lr; 0,0,0,0; 0,rl,0,rr]

/-- Distinct images of the two markings. The double cover contributes its
half-weight and deck denominator. The chain has the node on the center. -/
def oppositeWeight (n : ℕ) (w t : Coefficient) : Coefficient :=
  4*(t+w/2)/w^4/2*(w/2)^n - w*t/w^5*w^n

/-- Equal images of the two markings. They lie on distinct labelled leaves,
or on the same center when the old power fills its one-dimensional space. -/
def sameWeight (n : ℕ) (w t : Coefficient) : Coefficient :=
  (-w)*(t+w)/(2*(-w)^5)*(-w)^n + if n = 1 then w*t/(2*w^4) else 0

/-- Paired matrix on fixed states at old power n. The primary vanishes.
Both orientations use the outgoing tangent of the attaching image. -/
def doubleFixed : ℕ → M
  | 0 => 0
  | n+1 => wallBlock (sameWeight (n+1) (x-y) y) (oppositeWeight (n+1) (x-y) y)
      (oppositeWeight (n+1) (y-x) x) (sameWeight (n+1) (y-x) x)

/-- The two lower indices in the original toric basis. -/
def doubleToric (n : ℕ) : M :=
  CalibrationSpectrum.pull (request X).restrictions (doubleFixed n)

/-- Raising only the attaching state gives the order n+1 operator. -/
def doubleOperator (n : ℕ) : M := (tables X).inverseMetric * doubleToric n

/-- The order k calibration on the full energy-two window. Zero and both
generators keep their original all-order conventions. -/
def allCalibration : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient)
  | 0, b => GeneratorProjection.calibration X 0 b
  | n+1, b => if b = β then (doubleOperator n).mulVecLin
    else GeneratorProjection.calibration X (n+1) b

/-- Both generator restrictions agree with the primitive calibration. -/
theorem allCalibration_generator (k : ℕ) (d : Fin 2) :
    allCalibration k (generator X d) = GeneratorProjection.calibration X k (generator X d) := by
  cases k with
  | zero => rfl
  | succ n =>
    have h : ∀ j : Fin 2, generator X j ≠ β := by decide +kernel
    rw [allCalibration, if_neg (h d)]

/-- The attaching column of the order n+1 operator at 2E. -/
theorem allCalibration_double (n : ℕ) (j : Fin 4) :
    allCalibration (n+1) β (Pi.single j 1) = (doubleOperator n).col j := by
  rw [allCalibration, if_pos rfl, mulVecLin_apply, mulVec_single_one]

/-- Lowering the node recovers the full paired matrix at any order. -/
theorem lower_double (n : ℕ) :
    (tables X).metric * doubleOperator n = doubleToric n := by
  rw [doubleOperator, ← Matrix.mul_assoc, (accepted X).metric_mul_inverse, Matrix.one_mul]

/-- In fixed coordinates only multiplication by the row Euler weight remains. -/
theorem restrict_double (n : ℕ) :
    (request X).restrictions * doubleOperator n = Λ * doubleFixed n * (request X).restrictions := by
  let V := (tables X).inverse
  have hp : (request X).restrictions * V = 1 := by
    rw [← (accepted X).restrictions_eq]
    exact (accepted X).restrictions_inverse
  have ht : V.transpose * (request X).restrictions.transpose = 1 := by
    rw [← transpose_mul, hp, transpose_one]
  have hi : (tables X).inverseMetric = V * Λ * V.transpose := by
    rw [(accepted X).inverseMetric_eq, (accepted X).euler_eq]
  rw [doubleOperator, hi, doubleToric, CalibrationSpectrum.pull, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp,
    Matrix.one_mul, Matrix.mul_assoc Λ V.transpose, ht, Matrix.mul_one]

/-- A single raised endpoint value at retained power n at least two.
The input values a and b are restrictions at the source and opposite end. -/
def tailRestriction (n : ℕ) (w t a b : Coefficient) : Coefficient :=
  w*t * ((4*(t+w/2)/w^4/2*(w/2)^n - w*t/w^5*w^n) * b +
    ((-w)*(t+w)/(2*(-w)^5)*(-w)^n)*a)

/-- Row-wise raising on the exceptional wall. -/
theorem restrict_wall (l r s t : Coefficient) (a : Fin 4 → Coefficient) :
    (Λ * wallBlock l r s t) *ᵥ a =
      ![0, (x-y)*y*(r*a 3+l*a 1), 0, (y-x)*x*(s*a 1+t*a 3)] := by
  rw [← mulVec_mulVec]
  funext i
  rw [mulVec_diagonal, mulVec_apply_eq_sum, Fin.sum_univ_four]
  fin_cases i <;> simp +decide [wallBlock, request, SurfaceFrames.OneBlowup.request,
    Matrix.cons_val_two, Matrix.cons_val_three] <;> ring_nf <;> simp only [true_or]

/-- The full action on a flat state restricts to the two exceptional endpoints.
All weights retain their signs, including the two opposite half-weights. -/
theorem all_restriction (m : ℕ) (a : Fin 4 → Coefficient) :
    (request X).restrictions *ᵥ allCalibration (m+3) β a =
      ![0, tailRestriction (m+2) (x-y) y (a 0 + y*a 2) (a 0 + x*a 2),
        0, tailRestriction (m+2) (y-x) x (a 0 + x*a 2) (a 0 + y*a 2)] := by
  rw [allCalibration, if_pos rfl, mulVecLin_apply, mulVec_mulVec, restrict_double,
    ← mulVec_mulVec, doubleFixed, restrict_wall]
  have r₁ : ((request X).restrictions *ᵥ a) 1 = a 0 + y*a 2 := by
    rw [mulVec_apply_eq_sum, Fin.sum_univ_four]
    change 1 * a 0 + 0 * a 1 + y * a 2 + 0 * a 3 = _
    ring
  have r₃ : ((request X).restrictions *ᵥ a) 3 = a 0 + x*a 2 := by
    rw [mulVec_apply_eq_sum, Fin.sum_univ_four]
    change 1 * a 0 + 0 * a 1 + x * a 2 + 0 * a 3 = _
    ring
  rw [r₁, r₃]
  simp only [tailRestriction, oppositeWeight, sameWeight, Nat.reduceEqDiff, if_false, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow

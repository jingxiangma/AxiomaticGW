/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicHodge
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliEdge

/-! # Cubic Taylor, forgotten marking and two-flag weights in the genus-two graph -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open EquivariantCoefficients EquivariantCalibrationReplay PowerSeries
open EllipticClassicalDiagonal (diagonal tangent)
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop

variable (X : SurfaceTarget) (i : Index X)

private theorem three_taylor {K : Type*} [Field K] [CharZero K] (u v : K) :
    taylor u v 3 = logWeight u v 1 ^ 3 / 6 + logWeight u v 3 := by
  have d0 : Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} := rfl
  have d1 : Finset.HasAntidiagonal.antidiagonal 1 = {(1,0), (0,1)} := by decide
  have d2 : Finset.HasAntidiagonal.antidiagonal 2 = {(2,0), (1,1), (0,2)} := by decide
  have d3 : Finset.HasAntidiagonal.antidiagonal 3 = {(3,0), (2,1), (1,2), (0,3)} := by decide
  have l0 : logWeight u v 0 = 0 := if_neg (by decide)
  have l2 : logWeight u v 2 = 0 := if_neg (by decide)
  norm_num [taylor, powerWeight, Finset.sum_range_succ, Nat.factorial_succ, d0, d1, d2, d3, l0, l2]
  ring

/-- Both Bernoulli contributions to the actual loop entry at cubic order. -/
theorem cubic_entry : coeff 3 (entry X i) = diagonal X i ^ 3 / 6 + cubicLog X i := by
  rw [← taylor_eq, three_taylor]
  have h : logWeight (tangent X i 0) (tangent X i 1) 1 = diagonal X i := by
    simpa only [logWeight, logarithm, coeff_mk] using linear_logarithm X i
  rw [h, cubicLog]

/-- The original translation marking with fourth cotangent power. -/
theorem quartic_translation : coeff 4 (translation X i) =
    diagonal X i ^ 3 / 6 + cubicLog X i := by
  rw [translation, coeff_succ_X_mul 3, map_sub, coeff_one, if_neg (by decide), zero_sub]
  change -(coeff 3 (rescale (-1 : Coefficient) _)) = _
  rw [coeff_rescale, cubic_entry]
  ring

/-- Both powers on the same flag, in either branch order. -/
theorem square_flags :
    coeff 2 (coeff 0 (bivector X i)) =
        (request X).euler i * (diagonal X i ^ 3 / 6 + cubicLog X i) ∧
    coeff 0 (coeff 2 (bivector X i)) = coeff 2 (coeff 0 (bivector X i)) := by
  constructor
  · rw [right_axis]
    change -(_ * coeff 3 (rescale (-1 : Coefficient) _)) = _
    rw [coeff_rescale, cubic_entry]
    ring
  · simpa only [swap, coeff_mk] using
      congrArg (fun f : FlagSeries ↦ coeff 2 (coeff 0 f)) (swap_bivector X i)

/-- Splitting the two powers between the flags reverses the genuine cubic-log sign. -/
theorem mixed_flags : coeff 1 (coeff 1 (bivector X i)) =
    (request X).euler i * (diagonal X i ^ 3 / 3 - cubicLog X i) := by
  have h := congrArg (fun f : FlagSeries ↦ coeff 2 (coeff 1 f)) (bivector_numerator X i)
  simp only [flagSum, add_mul, map_add, coeff_succ_X_mul, coeff_C_mul, numerator,
    map_sub, left, coeff_map, coeff_mul_C, coeff_one, if_false, one_ne_zero,
    zero_sub, map_neg, mul_neg] at h
  change _ + _ = -(_ * (coeff 1 (rescale (-1 : Coefficient) (entry X i)) *
    coeff 2 (rescale (-1 : Coefficient) (entry X i)))) at h
  rw [coeff_rescale, coeff_rescale, linear_entry, quadratic_entry, (square_flags X i).1] at h
  linear_combination h

end AxiomaticGW.GKM.GenusTwoClassicalCubic

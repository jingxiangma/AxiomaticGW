/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicFlags

/-! # Quartic loop coefficients and all ordered cubic flag corrections -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuartic
open EquivariantCalibrationReplay EquivariantCoefficients PowerSeries
open EllipticClassicalDiagonal (diagonal)
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop
open GenusTwoClassicalCubic (cubicLog cubic_entry)

variable (X : SurfaceTarget) (i : Index X)

/-- The signed inverse identity fixes the even Taylor coefficient, including b times
the genuine cubic logarithm. -/
theorem quartic_entry :
    coeff 4 (entry X i) = diagonal X i ^ 4 / 24 + diagonal X i * cubicLog X i := by
  have d4 : Finset.HasAntidiagonal.antidiagonal 4 =
      {(4,0), (3,1), (2,2), (1,3), (0,4)} := by decide
  have h := congrArg (coeff 4) (signed_inverse X i)
  simp only [coeff_mul, evalNegHom, coeff_rescale, d4, coeff_one] at h
  norm_num [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, constant_entry, linear_entry,
    quadratic_entry, cubic_entry] at h
  linear_combination h / 2

/-- A single marking of fifth cotangent degree enters with negative quartic coefficient. -/
theorem quintic_translation : coeff 5 (translation X i) =
    -(diagonal X i ^ 4 / 24 + diagonal X i*cubicLog X i) := by
  rw [translation, coeff_succ_X_mul 4, map_sub, coeff_one, if_neg (by decide), zero_sub]
  change -(coeff 4 (rescale (-1 : Coefficient) _)) = _
  rw [coeff_rescale, quartic_entry]
  ring

/-- Cubic flag degree on one node, keeping both pure and both mixed placements. -/
theorem cubic_flags :
    coeff 3 (coeff 0 (bivector X i)) =
        -((request X).euler i * (diagonal X i ^ 4 / 24 + diagonal X i*cubicLog X i)) ∧
    coeff 0 (coeff 3 (bivector X i)) = coeff 3 (coeff 0 (bivector X i)) ∧
    coeff 2 (coeff 1 (bivector X i)) = -((request X).euler i * diagonal X i^4 / 8) ∧
    coeff 1 (coeff 2 (bivector X i)) = coeff 2 (coeff 1 (bivector X i)) := by
  have axis : coeff 3 (coeff 0 (bivector X i)) =
      -((request X).euler i * (diagonal X i ^ 4 / 24 + diagonal X i*cubicLog X i)) := by
    rw [right_axis]
    change -(_ * coeff 4 (rescale (-1 : Coefficient) _)) = _
    rw [coeff_rescale, quartic_entry]
    ring
  refine ⟨axis, ?_, ?_, ?_⟩
  · simpa only [swap, coeff_mk] using
      congrArg (fun f : FlagSeries ↦ coeff 3 (coeff 0 f)) (swap_bivector X i)
  · have h := congrArg (fun f : FlagSeries ↦ coeff 3 (coeff 1 f)) (bivector_numerator X i)
    simp only [flagSum, add_mul, map_add, coeff_succ_X_mul, coeff_C_mul, numerator,
      map_sub, left, coeff_map, coeff_mul_C, coeff_one, if_false, one_ne_zero, zero_sub,
      map_neg, mul_neg] at h
    change _ + _ = -(_ * (coeff 1 (rescale (-1 : Coefficient) (entry X i)) *
      coeff 3 (rescale (-1 : Coefficient) (entry X i)))) at h
    rw [coeff_rescale, coeff_rescale, linear_entry, cubic_entry, axis] at h
    linear_combination h
  · simpa only [swap, coeff_mk] using
      congrArg (fun f : FlagSeries ↦ coeff 2 (coeff 1 f)) (swap_bivector X i)

end AxiomaticGW.GKM.GenusTwoClassicalQuartic

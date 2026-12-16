/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalJet
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliLoop

/-! # All-order jet certificates for the classical toric calibration

The existing tangent-character Bernoulli loop and its forgotten-mark translation
satisfy the interchange equations in the same unnormalized fixed-point basis.
This is the classical Novikov coefficient of the three surface calibrations.
-/

@[expose] public section
namespace AxiomaticGW.GKM.ClassicalBernoulliLoop

open Matrix PowerSeries GiventalJet EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open EquivariantCoefficients (Coefficient)

variable (Y : SurfaceTarget)

/-- Every finite truncation of the classical Bernoulli loop passes the generic
symplectic and flat-unit certificate in the accepted Euler frame. -/
theorem certifiedJet (N : ℕ) :
    Certified N (request Y).euler (matrixCoeff (matrix Y)) (vectorCoeff (translation Y)) := by
  apply of_series
  · rw [← (accepted Y).euler_eq]
    exact (accepted Y).euler_ne_zero
  · funext i j
    by_cases h : i = j
    · subst j
      simp only [matrixCoeff, matrix, diagonal_apply_eq, coeff_zero_eq_constantCoeff_apply,
        constant_entry, Matrix.one_apply_eq]
    · simp only [matrixCoeff, matrix, diagonal_apply_ne _ h, map_zero, Matrix.one_apply_ne h]
  · rw [matrix, diagonal_map (map_zero _), diagonal_transpose, metric, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_right_comm, mul_comm (evalNegHom _), signed_inverse, one_mul]
  · intro i
    rw [matrix, mulVec_diagonal, mulVec_diagonal, Pi.one_apply, mul_one, translation,
      mul_left_comm, mul_sub, mul_one, signed_inverse]

end AxiomaticGW.GKM.ClassicalBernoulliLoop

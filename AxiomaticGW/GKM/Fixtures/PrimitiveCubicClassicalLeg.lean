/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet
public import AxiomaticGW.GKM.GiventalGraphAction

/-! # Classical marked legs through the cubic jet

The diagonal Bernoulli loop selects a single projector. Its adjoint cancels
the two metric factors and leaves the coefficient at the negative cotangent.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicClassicalLeg

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open GiventalGraphAction (factors)
open ClassicalBernoulliLoop (certifiedJet)
open GenusTwoClassicalCubic (leg cubicLog leg_native)

/-- The inverse classical leg multiplies the chosen component of any insertion. -/
theorem leg_eq (X : SurfaceTarget) (p : ℕ) (hp : p ≤ 3) (i : Index X)
    (a : Index X → Coefficient) :
    (factors (certifiedJet X 3)).leg p i a =
      leg (diagonal X i) (cubicLog X i) p * a i := by
  simp only [factors, GiventalGraphAction.leg, GiventalJet.matrixCoeff,
    ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply, apply_ite (PowerSeries.coeff _),
    map_zero, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_right_comm _ _ ((request X).euler i)⁻¹,
    mul_inv_cancel₀ ((certifiedJet X 3).euler_ne i), one_mul]
  have h := leg_native X i ⟨p, Nat.lt_succ_of_le hp⟩
  simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale] at h
  rw [h]

end AxiomaticGW.GKM.PrimitiveCubicClassicalLeg

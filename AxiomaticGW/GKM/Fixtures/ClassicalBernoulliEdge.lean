/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliLoop

/-! # The two-flag edge series of the classical toric loop

The outer variable is the first cotangent flag and the inner variable is
the second. A signed divided difference constructs an edge over the power
series ring without inverting the sum of its variables.
-/

@[expose] public section
namespace AxiomaticGW.GKM.ClassicalBernoulliLoop
open EquivariantCoefficients PowerSeries
open BlowupQuantumIdempotents (Index)
noncomputable section

/-- Series in the two ordered cotangent variables, with the first flag as the outer variable. -/
abbrev FlagSeries := PowerSeries (PowerSeries Coefficient)

/-- The two ordered cotangent flags. -/
def flagSum : FlagSeries := PowerSeries.X + PowerSeries.C PowerSeries.X

/-- Put a univariate series on the first ordered flag. -/
def left (f : PowerSeries Coefficient) : FlagSeries := map PowerSeries.C f

/-- Coefficients of the signed divided difference of a single series. -/
def divided (f : PowerSeries Coefficient) : FlagSeries :=
  .mk fun p ↦ .mk fun q ↦ (-1 : Coefficient)^p * coeff (p+q+1) f

/-- Multiplying by the sum of flags gives the difference of the two specializations. -/
theorem flagSum_divided (f : PowerSeries Coefficient) :
    flagSum * divided f = PowerSeries.C f - left (evalNegHom f) := by
  ext p q
  rw [flagSum, add_mul, map_add, map_add, coeff_C_mul, map_sub, map_sub]
  change _ = coeff q (coeff p (PowerSeries.C f)) -
    coeff q (coeff p (map PowerSeries.C (rescale (-1 : Coefficient) f)))
  rw [coeff_map, coeff_rescale]
  cases p with
  | zero =>
    rw [coeff_zero_X_mul, map_zero, coeff_zero_C, zero_add]
    cases q with
    | zero => simp only [coeff_zero_X_mul, pow_zero, one_mul,
        coeff_zero_C, sub_self]
    | succ q => simp only [coeff_succ_X_mul, divided, coeff_mk, pow_zero, one_mul,
        zero_add, coeff_succ_C, sub_zero]
  | succ p =>
    rw [coeff_succ_X_mul, coeff_succ_C, map_zero, zero_sub]
    cases q with
    | zero =>
      simp only [coeff_zero_X_mul, add_zero, divided, coeff_mk,
        coeff_zero_C, pow_succ, mul_neg_one, neg_mul, neg_neg]
    | succ q =>
      simp only [coeff_succ_X_mul, divided, coeff_mk,
        coeff_succ_C, neg_zero, pow_succ, mul_neg_one, neg_mul]
      rw [show p + (q + 1) = (p + 1) + q by omega, add_neg_cancel]

/-- Reverse the order of the node flags coefficient by coefficient. -/
def swap (f : FlagSeries) : FlagSeries := .mk fun p ↦ .mk fun q ↦ coeff p (coeff q f)

private theorem swap_flagSum_mul (f : FlagSeries) :
    swap (flagSum * f) = flagSum * swap f := by
  ext p q
  simp only [swap, coeff_mk, flagSum, add_mul, map_add, coeff_C_mul]
  cases p <;> cases q <;>
    simp only [coeff_zero_X_mul, coeff_succ_X_mul, coeff_mk, map_zero, zero_add, add_zero,
      add_comm]

variable (Y : SurfaceTarget) (i : Index Y)

/-- The PPZ edge numerator in the unnormalized projector basis. -/
def numerator : FlagSeries :=
  let f := evalNegHom (entry Y i)
  PowerSeries.C (PowerSeries.C ((EquivariantCalibrationReplay.request Y).euler i)) *
    (1 - left f * PowerSeries.C f)

/-- The unique classical edge, with both cotangent variables retained. -/
def bivector : FlagSeries :=
  let f := evalNegHom (entry Y i)
  Neg.neg (PowerSeries.C (PowerSeries.C ((EquivariantCalibrationReplay.request Y).euler i)) *
    left f * divided f)

/-- The flag sum times the constructed edge equals the actual metric numerator. -/
theorem bivector_numerator : flagSum * bivector Y i = numerator Y i := by
  let f := evalNegHom (entry Y i)
  have hinv : f * evalNegHom f = 1 := by
    simpa only [f, map_mul, map_one] using congrArg evalNegHom (signed_inverse Y i)
  have hleft : left f * left (evalNegHom f) = 1 := by
    unfold left
    rw [← map_mul, hinv, map_one]
  change flagSum * -(_ * left f * divided f) = _ * (1 - left f * PowerSeries.C f)
  rw [mul_neg, ← mul_assoc, mul_comm flagSum, mul_assoc _ flagSum, flagSum_divided]
  linear_combination
    (PowerSeries.C (PowerSeries.C ((EquivariantCalibrationReplay.request Y).euler i))) * hleft

private theorem flagSum_ne_zero : flagSum ≠ 0 := by
  intro h
  have he := congrArg (fun f : FlagSeries ↦ coeff 0 (coeff 1 f)) h
  simp only [flagSum, map_add, coeff_one_X, coeff_succ_C,
    add_zero, coeff_one, if_true, map_zero, one_ne_zero] at he

/-- The regular quotient is uniquely determined by the two-flag metric numerator. -/
theorem bivector_unique (e : FlagSeries) (h : flagSum * e = numerator Y i) :
    e = bivector Y i :=
  mul_left_cancel₀ flagSum_ne_zero (h.trans (bivector_numerator Y i).symm)

/-- Both distinguished branches give the same series after exchange. -/
theorem swap_bivector : swap (bivector Y i) = bivector Y i := by
  apply mul_left_cancel₀ flagSum_ne_zero
  rw [← swap_flagSum_mul, bivector_numerator]
  ext p q
  simp only [numerator, swap, coeff_mk, coeff_C_mul, map_sub, coeff_mul_C,
    left, coeff_map]
  cases p <;> cases q <;> simp only [coeff_one, Nat.succ_ne_zero, if_false, if_true,
    map_zero, mul_comm]

/-- All terms with no cotangent power on the first flag are determined by the next
coefficient of the inverse loop on the other flag. -/
theorem right_axis (q : ℕ) : coeff q (coeff 0 (bivector Y i)) =
    -((EquivariantCalibrationReplay.request Y).euler i * coeff (q+1) (evalNegHom (entry Y i))) := by
  have hmul (f g : FlagSeries) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
  have h0 : coeff 0 (evalNegHom (entry Y i)) = 1 := by
    change coeff 0 (rescale (-1 : Coefficient) _) = 1
    rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, constant_entry]
  simp only [bivector, map_neg, hmul, coeff_zero_C, left, coeff_map, h0, map_one, mul_one,
    coeff_C_mul, divided, coeff_mk, pow_zero, one_mul, zero_add]

/-- The two ordered first cotangent corrections have the same negative quadratic weight. -/
theorem first_flags :
    coeff 1 (coeff 0 (bivector Y i)) =
      -((EquivariantCalibrationReplay.request Y).euler i *
        EllipticClassicalDiagonal.diagonal Y i ^ 2 / 2) ∧
    coeff 0 (coeff 1 (bivector Y i)) = coeff 1 (coeff 0 (bivector Y i)) := by
  constructor
  · rw [right_axis]
    change -(_ * coeff 2 (rescale (-1 : Coefficient) _)) = _
    rw [coeff_rescale, neg_one_sq, one_mul, quadratic_entry, mul_div_assoc]
  · simpa only [swap, coeff_mk] using
      congrArg (fun f : FlagSeries ↦ coeff 1 (coeff 0 f)) (swap_bivector Y i)

/-- The leading node weight equals the coefficient already used in the elliptic graph. -/
theorem constant_bivector :
    coeff 0 (coeff 0 (bivector Y i)) =
      EllipticClassicalDiagonal.edge Y (EllipticClassicalDiagonal.diagonal Y) i := by
  rw [right_axis]
  change -(_ * coeff 1 (rescale (-1 : Coefficient) _)) = _
  rw [coeff_rescale, pow_one, neg_one_mul, linear_entry, mul_neg, neg_neg,
    EllipticClassicalDiagonal.edge, mul_comm]

end
end AxiomaticGW.GKM.ClassicalBernoulliLoop

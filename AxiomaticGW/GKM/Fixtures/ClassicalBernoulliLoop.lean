/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDiagonal
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Classical Bernoulli normalization in the toric fixed-point basis

Givental's Theorem 9.1 (arXiv:math/0108100) uses the cotangent characters in
the classical logarithm of the R-matrix. Their odd inverse powers introduce
a minus sign when written using the two tangent characters of the source.
The opposite-parameter identity below holds as a full formal power series.
-/

@[expose] public section
namespace AxiomaticGW.GKM.ClassicalBernoulliLoop
open EquivariantCoefficients PowerSeries
open EllipticClassicalDiagonal (tangent)
open BlowupQuantumIdempotents (Index)
noncomputable section

variable (Y : SurfaceTarget) (i : Index Y)

/-- Givental's odd logarithm in the classical Novikov limit, in tangent coordinates. -/
def logarithm : PowerSeries Coefficient :=
  .mk fun n ↦ if Odd n then
    -(bernoulli (n+1) : Coefficient) / ((n : Coefficient) * (n+1)) *
      ((tangent Y i 0)⁻¹ ^ n + (tangent Y i 1)⁻¹ ^ n)
    else 0

theorem constant_logarithm : constantCoeff (logarithm Y i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, logarithm, coeff_mk, if_neg (by decide)]

private theorem valid : HasSubst (logarithm Y i) :=
  HasSubst.of_constantCoeff_zero' (constant_logarithm Y i)

/-- The sign change of the loop parameter negates the full logarithm. -/
theorem odd_logarithm : evalNegHom (logarithm Y i) = -logarithm Y i := by
  ext n
  change coeff n (rescale (-1 : Coefficient) _) = _
  rw [coeff_rescale, map_neg, logarithm, coeff_mk]
  by_cases h : Odd n
  · rw [if_pos h, h.neg_one_pow, neg_one_mul]
  · rw [if_neg h, mul_zero, neg_zero]

/-- The complete diagonal series at a fixed toric point. -/
def entry : PowerSeries Coefficient := subst (logarithm Y i) (exp Coefficient)

private theorem neg_subst (f : PowerSeries Coefficient) :
    evalNegHom f = subst ((-1 : Coefficient) • PowerSeries.X) f :=
  rescale_eq_subst _ _

private theorem commute_neg (f : PowerSeries Coefficient) :
    evalNegHom (subst (logarithm Y i) f) = subst (logarithm Y i) (evalNegHom f) := by
  let z : PowerSeries Coefficient := (-1 : Coefficient) • PowerSeries.X
  have hz : HasSubst z := HasSubst.smul_X' _
  rw [neg_subst, neg_subst f, subst_comp_subst_apply (valid Y i) hz,
    subst_comp_subst_apply hz (valid Y i), ← neg_subst, odd_logarithm]
  congr 1
  rw [subst_smul (valid Y i), subst_X (valid Y i), neg_one_smul]

/-- The inverse is obtained by changing the sign of the loop parameter at every order. -/
theorem signed_inverse : entry Y i * evalNegHom (entry Y i) = 1 := by
  rw [entry, commute_neg, ← subst_mul (valid Y i), exp_mul_exp_neg_eq_one]
  rw [← coe_substAlgHom (valid Y i), map_one]

theorem constant_entry : constantCoeff (entry Y i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, entry, coeff_subst' (valid Y i),
    finsum_eq_single _ 0]
  · simp only [pow_zero, coeff_one, if_true, coeff_exp, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, one_smul]
  · intro n hn
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, constant_logarithm, zero_pow hn, smul_zero]

/-- The linear coefficient of the logarithm is the diagonal forced by the elliptic graph. -/
theorem linear_logarithm : coeff 1 (logarithm Y i) = EllipticClassicalDiagonal.diagonal Y i := by
  rw [logarithm, coeff_mk, if_pos (by decide), EllipticClassicalDiagonal.diagonal,
    (EllipticClassicalDiagonal.tangent_frame Y i).1,
    (EllipticClassicalDiagonal.tangent_frame Y i).2]
  norm_num [bernoulli_two]
  field_simp [EllipticClassicalDiagonal.tangent_ne_zero Y i 0,
    EllipticClassicalDiagonal.tangent_ne_zero Y i 1]
  ring

/-- The classical exponential has this same first Taylor coefficient. -/
theorem linear_entry : coeff 1 (entry Y i) = EllipticClassicalDiagonal.diagonal Y i := by
  rw [entry, coeff_subst' (valid Y i), finsum_eq_single _ 1]
  · simpa only [pow_one, coeff_exp, Nat.factorial_one, Nat.cast_one, div_one, map_one,
      one_smul] using linear_logarithm Y i
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [pow_zero, coeff_one, one_ne_zero, if_false, smul_zero]
    · rw [coeff_one_pow, constant_logarithm, zero_pow (by omega), mul_zero, smul_zero]

/-- The even quadratic coefficient is forced by the opposite-parameter identity. -/
theorem quadratic_entry : coeff 2 (entry Y i) = EllipticClassicalDiagonal.diagonal Y i ^ 2 / 2 := by
  have h := congrArg (coeff 2) (signed_inverse Y i)
  have htwo : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) =
      {(0, 2), (1, 1), (2, 0)} := by decide
  change coeff 2 (entry Y i * rescale (-1 : Coefficient) (entry Y i)) = coeff 2 1 at h
  rw [coeff_mul, htwo] at h
  norm_num [coeff_rescale, coeff_zero_eq_constantCoeff_apply, constant_entry,
    linear_entry, coeff_one] at h
  linear_combination h / 2

/-- The classical Givental loop in the unnormalized projector frame. -/
def matrix : Matrix (Index Y) (Index Y) (PowerSeries Coefficient) :=
  Matrix.diagonal (entry Y)

/-- With the actual fixed-point metric, the opposite-parameter transpose is the
symplectic adjoint of the complete classical loop. -/
theorem symplectic :
    (matrix Y).transpose * Matrix.diagonal (fun j ↦
        PowerSeries.C ((EquivariantCalibrationReplay.request Y).euler j)⁻¹) *
      Matrix.diagonal (fun j ↦ evalNegHom (entry Y j)) =
    Matrix.diagonal (fun j ↦
      PowerSeries.C ((EquivariantCalibrationReplay.request Y).euler j)⁻¹) := by
  rw [matrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [mul_right_comm, signed_inverse, one_mul]

/-- The flat-unit translation is determined by the inverse loop in each projector. -/
def translation : PowerSeries Coefficient := PowerSeries.X * (1 - evalNegHom (entry Y i))

/-- There is no constant or linear translation. The quadratic term is the very
diagonal that occurs on the forgotten elliptic marking. -/
theorem translation_coefficients :
    coeff 0 (translation Y i) = 0 ∧ coeff 1 (translation Y i) = 0 ∧
      coeff 2 (translation Y i) = EllipticClassicalDiagonal.diagonal Y i := by
  unfold translation
  rw [coeff_zero_X_mul, coeff_succ_X_mul 0, coeff_succ_X_mul 1, map_sub, map_sub]
  change _ ∧ _ - coeff 0 (rescale (-1 : Coefficient) _) = _ ∧
    _ - coeff 1 (rescale (-1 : Coefficient) _) = _
  simp only [coeff_rescale, pow_zero, one_mul, pow_one, neg_one_mul, coeff_one,
    if_true, one_ne_zero, if_false, coeff_zero_eq_constantCoeff_apply, constant_entry,
    sub_self, zero_sub, neg_neg, linear_entry, and_self]

/-- The cubic forgotten insertion uses the negative quadratic coefficient of the
inverse loop and contributes to codimension two after forgetting. -/
theorem cubic_translation : coeff 3 (translation Y i) =
    -(EllipticClassicalDiagonal.diagonal Y i ^ 2 / 2) := by
  rw [translation, coeff_succ_X_mul 2, map_sub, coeff_one, if_neg (by decide), zero_sub]
  change -(coeff 2 (rescale (-1 : Coefficient) _)) = _
  rw [coeff_rescale, neg_one_sq, one_mul, quadratic_entry]

end
end AxiomaticGW.GKM.ClassicalBernoulliLoop

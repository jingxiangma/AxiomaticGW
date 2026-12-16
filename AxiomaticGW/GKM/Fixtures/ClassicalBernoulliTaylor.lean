/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliLoop
public import Mathlib.RingTheory.PowerSeries.Order

/-! # Finite Taylor coefficients of the classical toric loop

A query of order n needs at most n logarithm factors. Each power is evaluated
by convolution of two finite degree lists. The same evaluator works over the
rational field for rational characters and over the exact torus fraction field.
-/

@[expose] public section
namespace AxiomaticGW.GKM.ClassicalBernoulliLoop
open EquivariantCoefficients PowerSeries
open EllipticClassicalDiagonal (tangent)
open BlowupQuantumIdempotents (Index)

section
variable {K : Type*} [Field K] [CharZero K]

/-- The logarithm coefficient computed with two supplied tangent weights. -/
def logWeight (u v : K) (n : ℕ) : K :=
  if Odd n then -(bernoulli (n+1) : K) / ((n : K)*(n+1)) * (u⁻¹ ^ n + v⁻¹ ^ n) else 0

/-- Coefficient at a fixed order for a finite number of logarithm factors. -/
def powerWeight (u v : K) : ℕ → ℕ → K
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      powerWeight u v k p.1 * logWeight u v p.2

/-- Finite exact arithmetic for the requested classical Taylor order. -/
def taylor (u v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), powerWeight u v k n / (k.factorial : K)

end

/-- Multiplication by the total Euler power clears one inverse-weight monomial. -/
theorem clear_inverse_monomial {K : Type*} [Field K] (u v c : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (p q : ℕ) :
    (c * u⁻¹ ^ p * v⁻¹ ^ q) * (u * v) ^ (p + q) = c * u ^ q * v ^ p := by
  calc
    _ = ((u ^ p)⁻¹ * u ^ p) * ((v ^ q)⁻¹ * v ^ q) * (c * u ^ q * v ^ p) := by
      simp only [mul_pow, pow_add, inv_pow]
      ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero p hu), inv_mul_cancel₀ (pow_ne_zero q hv),
      one_mul, one_mul]

variable (Y : SurfaceTarget) (i : Index Y)

private theorem powerWeight_eq (k n : ℕ) :
    powerWeight (tangent Y i 0) (tangent Y i 1) k n = coeff n (logarithm Y i ^ k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one, powerWeight]
  | succ k ih =>
    rw [powerWeight, pow_succ, coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [ih, logarithm, coeff_mk]
    rfl

/-- The finite evaluator recovers every coefficient of the certified exponential.
Orders above the current cotangent degree make no contribution to the substitution. -/
theorem taylor_eq (n : ℕ) :
    taylor (tangent Y i 0) (tangent Y i 1) n = coeff n (entry Y i) := by
  let L := logarithm Y i
  have hl : HasSubst L := HasSubst.of_constantCoeff_zero' (constant_logarithm Y i)
  rw [taylor, entry, coeff_subst' hl, finsum_eq_sum_of_support_subset (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k _
    dsimp only [L]
    rw [powerWeight_eq, coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast]
    ring
  · intro k hk
    by_contra h
    have hbound : n + 1 ≤ k := by simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using h
    have hnk : n < k := by omega
    have hz := le_order_pow_of_constantCoeff_eq_zero k (constant_logarithm Y i)
    have h0 := coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hnk) hz)
    apply hk
    change coeff k (exp Coefficient) • coeff n (logarithm Y i ^ k) = 0
    rw [h0, smul_zero]

/-- Compare a submitted fraction with a Taylor entry using a polynomial identity after
clearing the Euler weight. The submitted denominator may be any nonzero representative. -/
theorem entry_eq_of_cross_mul (n : ℕ) (a b P : Coefficient) (hb : b ≠ 0)
    (hT : taylor (tangent Y i 0) (tangent Y i 1) n *
      (tangent Y i 0 * tangent Y i 1) ^ n = P)
    (hP : a * (tangent Y i 0 * tangent Y i 1) ^ n = P * b) :
    a / b = coeff n (entry Y i) := by
  have hE := pow_ne_zero n (mul_ne_zero (EllipticClassicalDiagonal.tangent_ne_zero Y i 0)
    (EllipticClassicalDiagonal.tangent_ne_zero Y i 1))
  calc
    a / b = P / (tangent Y i 0 * tangent Y i 1) ^ n := (div_eq_div_iff hb hE).mpr hP
    _ = taylor (tangent Y i 0) (tangent Y i 1) n := (div_eq_iff hE).mpr hT.symm
    _ = coeff n (entry Y i) := taylor_eq Y i n

/-- The shift and parameter reversal determine the complete classical flat-unit translation
from the diagonal Taylor entries of the positive loop. -/
theorem translation_coeff_succ (n : ℕ) :
    coeff (n + 1) (translation Y i) =
      (if n = 0 then 1 else 0) - (-1 : Coefficient) ^ n * coeff n (entry Y i) := by
  rw [translation, coeff_succ_X_mul, map_sub, coeff_one]
  change _ - coeff n (rescale (-1 : Coefficient) _) = _
  rw [coeff_rescale]

/-- At the first genuinely cubic logarithm term the cotangent convention changes
the negative Bernoulli number into a positive inverse-cube contribution. -/
theorem logWeight_three {K : Type*} [Field K] [CharZero K] (u v : K) :
    logWeight u v 3 = (u⁻¹ ^ 3 + v⁻¹ ^ 3) / 360 := by
  rw [logWeight, if_pos (by decide), bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
    bernoulli'_four]
  push_cast
  ring

end AxiomaticGW.GKM.ClassicalBernoulliLoop

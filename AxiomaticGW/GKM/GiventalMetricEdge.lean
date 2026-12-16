/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalJet

/-! # Two-flag division over a commutative coefficient ring

The two ordered flags carry independent cotangent powers. A jet through order
`N` determines the inverse-metric edge through total degree `N - 1`.
The division takes place coefficient by coefficient and preserves mixed entries.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalMetricEdge
open Matrix PowerSeries GiventalJet

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Coefficient of the difference between the inverse metric and its transport by
both inverse loops, written using the signed adjoint of the positive loop. -/
def numerator (g e : ι → K) (R : ℕ → Matrix ι ι K) (p q : ℕ) (i j : ι) : K :=
  (if p + q = 0 ∧ i = j then e i else 0) -
    (-1 : K)^(p + q) * (e i * e j) * ∑ k, R p k i * g k * R q k j

/-- The regular quotient by the sum of the cotangent flags. -/
def edge (g e : ι → K) (R : ℕ → Matrix ι ι K) (p q : ℕ) (i j : ι) : K :=
  ∑ a ∈ Finset.range (q + 1), (-1 : K)^a * numerator g e R (p + 1 + a) (q - a) i j

variable {N : ℕ} {g e : ι → K} {R : ℕ → Matrix ι ι K}

/-- Metric and opposite-parameter relations needed for sewing at finite order. -/
structure Laws (N : ℕ) (g e : ι → K) (R : ℕ → Matrix ι ι K) : Prop where
  /-- The inverse norm times the norm of every idempotent is one. -/
  reciprocal : ∀ i, e i * g i = 1
  /-- The metric is preserved through the specified order. -/
  symplectic : ∀ n : Fin (N + 1), ∀ i j,
    (∑ a ∈ Finset.range (n + 1), ∑ k, (-1 : K)^a * R a k i * g k * R (n - a) k j) =
      if n.val = 0 ∧ i = j then g i else 0

private theorem numerator_swap (p q : ℕ) (i j : ι) :
    numerator g e R p q i j = numerator g e R q p j i := by
  by_cases hij : i = j
  · subst j
    unfold numerator
    rw [Nat.add_comm q p]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · unfold numerator
    simp only [hij, Ne.symm hij, and_false, if_false, zero_sub]
    rw [Nat.add_comm q p, mul_comm (e j) (e i)]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem signed_sum (h : Laws N g e R) (n : ℕ) (hn : n ≤ N) (hn0 : n ≠ 0)
    (i j : ι) : ∑ a ∈ Finset.range (n + 1), (-1 : K)^a * numerator g e R a (n - a) i j = 0 := by
  let c := -((-1 : K)^n * (e i * e j))
  calc
    _ = c * (∑ a ∈ Finset.range (n + 1), ∑ k,
        (-1 : K)^a * R a k i * g k * R (n - a) k j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have heq : a + (n - a) = n := by have := Finset.mem_range.mp ha; omega
      dsimp only [c]
      rw [numerator, heq, if_neg (fun h ↦ hn0 h.1), zero_sub, mul_neg, neg_mul]
      congr 1
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by
      rw [h.symplectic ⟨n, by omega⟩ i j, if_neg (fun h ↦ hn0 h.1), mul_zero]

private theorem numerator_zero (h : Laws N g e R) (i j : ι) : numerator g e R 0 0 i j = 0 := by
  have hg := h.symplectic ⟨0, by omega⟩ i j
  change (∑ a ∈ Finset.range (0 + 1), ∑ k, (-1 : K)^a * R a k i * g k * R (0 - a) k j) = _ at hg
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    Nat.sub_zero, true_and] at hg
  simp only [numerator, Nat.add_zero, true_and, pow_zero, one_mul, hg]
  by_cases heq : i = j
  · subst j
    simp only [if_true, mul_assoc, h.reciprocal i, mul_one, sub_self]
  · simp only [if_neg heq, mul_zero, sub_self]

theorem axis_right (p : ℕ) (i j : ι) : edge g e R p 0 i j = numerator g e R (p + 1) 0 i j := by
  simp only [edge, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.add_zero,
    Nat.sub_zero, one_mul]

private theorem row_succ (p q : ℕ) (i j : ι) :
    edge g e R p (q + 1) i j =
      numerator g e R (p + 1) (q + 1) i j - edge g e R (p + 1) q i j := by
  unfold edge
  rw [Finset.sum_range_succ']
  simp only [pow_succ, mul_neg_one, neg_mul, Nat.add_zero, Nat.sub_zero, pow_zero, one_mul,
    Nat.add_sub_add_right, Finset.sum_neg_distrib]
  rw [sub_eq_neg_add]
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro a _
  rw [show p + 1 + (a + 1) = p + 1 + 1 + a by omega]

theorem axis_left (h : Laws N g e R) (q : ℕ) (hq : q + 1 ≤ N) (i j : ι) :
    edge g e R 0 q i j = numerator g e R 0 (q + 1) i j := by
  have hz := signed_sum h (q + 1) hq (Nat.succ_ne_zero _) i j
  rw [Finset.sum_range_succ'] at hz
  simp only [pow_succ, mul_neg_one, neg_mul, Nat.add_sub_add_right, Finset.sum_neg_distrib,
    pow_zero, Nat.sub_zero, one_mul] at hz
  change (∑ a ∈ Finset.range (q + 1), (-1 : K)^a * numerator g e R (0 + 1 + a) (q - a) i j) = _
  simpa only [Nat.zero_add, Nat.add_comm 1] using neg_add_eq_zero.mp hz

/-- The coefficient of the numerator equals the sum of the adjacent edge coefficients. -/
theorem interior (p q : ℕ) (i j : ι) :
    edge g e R p (q + 1) i j + edge g e R (p + 1) q i j = numerator g e R (p + 1) (q + 1) i j := by
  rw [row_succ, sub_add_cancel]

/-- Exchanging flags also transposes mixed fixed-point indices. -/
theorem flag_symmetry (h : Laws N g e R) (p q : ℕ) (hd : p + q + 1 ≤ N) (i j : ι) :
    edge g e R p q i j = edge g e R q p j i := by
  induction q generalizing p with
  | zero => rw [axis_right, axis_left h p (by omega), numerator_swap]
  | succ q ih =>
    rw [row_succ, numerator_swap, ih (p + 1) (by omega), ← interior q p j i, add_sub_cancel_left]

/-- A coefficient of bidegree `(p,q)` only reads matrix coefficients through `p + q + 1`. -/
theorem of_agree {S : ℕ → Matrix ι ι K} (p q : ℕ)
    (hR : ∀ n ≤ p + q + 1, R n = S n) (i j : ι) : edge g e R p q i j = edge g e S p q i j := by
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  simp only [numerator, hR (p + 1 + a) (by omega), hR (q - a) (by omega)]

/-- The two-flag series, with the first cotangent variable outermost. -/
noncomputable def series (g e : ι → K) (R : ℕ → Matrix ι ι K) (i j : ι) :
    PowerSeries (PowerSeries K) := .mk fun p ↦ .mk fun q ↦ edge g e R p q i j

/-- The two cotangent variables in the denominator of the sewing bivector. -/
noncomputable def flagSum (K : Type*) [CommRing K] : PowerSeries (PowerSeries K) :=
  X + C X

/-- In each available bidegree the sum of flags times the constructed edge is the
inverse-metric numerator. The bound includes both axes and degree zero. -/
theorem division (h : Laws N g e R) (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    coeff q (coeff p (flagSum K * series g e R i j)) = numerator g e R p q i j := by
  simp only [flagSum, add_mul, map_add, coeff_C_mul]
  cases p <;> cases q <;> simp only [coeff_zero_X_mul, coeff_succ_X_mul, map_zero, zero_add,
    add_zero, series, coeff_mk]
  · exact (numerator_zero h i j).symm
  · exact axis_left h _ (by omega) i j
  · exact axis_right _ i j
  · exact interior _ _ i j

end AxiomaticGW.GKM.GiventalMetricEdge

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMetricInverse

/-! # Two-flag Givental sewing in a localized idempotent basis

The two ordered flags carry independent cotangent powers. A jet through order
`N` determines the inverse-metric edge through total degree `N - 1`.
The division takes place coefficient by coefficient and preserves mixed entries.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalEdge
open Matrix PowerSeries GiventalJet

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Coefficient of the difference between the inverse metric and its transport by
both inverse loops, written using the signed adjoint of the positive loop. -/
def numerator (e : ι → K) (R : ℕ → Matrix ι ι K) (p q : ℕ) (i j : ι) : K :=
  (if p + q = 0 ∧ i = j then e i else 0) -
    (-1 : K)^(p + q) * (e i * e j) * ∑ k, R p k i * (e k)⁻¹ * R q k j

/-- The regular quotient by the sum of the cotangent flags. -/
def edge (e : ι → K) (R : ℕ → Matrix ι ι K) (p q : ℕ) (i j : ι) : K :=
  ∑ a ∈ Finset.range (q + 1), (-1 : K)^a * numerator e R (p + 1 + a) (q - a) i j

variable {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}

private theorem laws (h : Certified N e R T) :
    GiventalMetricEdge.Laws N (fun i ↦ (e i)⁻¹) e R :=
  ⟨fun i ↦ mul_inv_cancel₀ (h.euler_ne i), h.symplectic⟩

theorem axis_right (p : ℕ) (i j : ι) : edge e R p 0 i j = numerator e R (p + 1) 0 i j :=
  GiventalMetricEdge.axis_right p i j

theorem axis_left (h : Certified N e R T) (q : ℕ) (hq : q + 1 ≤ N) (i j : ι) :
    edge e R 0 q i j = numerator e R 0 (q + 1) i j :=
  GiventalMetricEdge.axis_left (laws h) q hq i j

/-- The numerator coefficient is the sum of the adjacent edge coefficients. -/
theorem interior (p q : ℕ) (i j : ι) :
    edge e R p (q + 1) i j + edge e R (p + 1) q i j = numerator e R (p + 1) (q + 1) i j :=
  GiventalMetricEdge.interior p q i j

/-- Exchanging flags also transposes mixed fixed-point indices. -/
theorem flag_symmetry (h : Certified N e R T) (p q : ℕ) (hd : p + q + 1 ≤ N) (i j : ι) :
    edge e R p q i j = edge e R q p j i :=
  GiventalMetricEdge.flag_symmetry (laws h) p q hd i j

/-- A coefficient of bidegree `(p,q)` only reads matrix coefficients through `p + q + 1`. -/
theorem of_agree {S : ℕ → Matrix ι ι K} (p q : ℕ)
    (hR : ∀ n ≤ p + q + 1, R n = S n) (i j : ι) : edge e R p q i j = edge e S p q i j := by
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  simp only [numerator, hR (p + 1 + a) (by omega), hR (q - a) (by omega)]

/-- The two-flag series, with the first cotangent variable outermost. -/
noncomputable def series (e : ι → K) (R : ℕ → Matrix ι ι K) (i j : ι) :
    PowerSeries (PowerSeries K) := .mk fun p ↦ .mk fun q ↦ edge e R p q i j

/-- The two cotangent variables in the denominator of the sewing bivector. -/
noncomputable def flagSum (K : Type*) [Field K] : PowerSeries (PowerSeries K) :=
  X + C X

/-- In each available bidegree the sum of flags times the constructed edge is the
inverse-metric numerator. The bound includes both axes and degree zero. -/
theorem division (h : Certified N e R T) (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    coeff q (coeff p (flagSum K * series e R i j)) = numerator e R p q i j :=
  GiventalMetricEdge.division (laws h) p q hd i j

/-- The leading node between any two idempotents uses their mixed linear loop entry. -/
theorem leading (h : Certified N e R T) (i j : ι) :
    edge e R 0 0 i j = e i * R 1 j i := by
  rw [axis_right, numerator, h.normalized]
  simp only [zero_add, Nat.add_zero, one_ne_zero, false_and, if_false, pow_one,
    zero_sub, neg_mul, neg_neg, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp [h.euler_ne j]

/-- At a positive jet order the metric symmetry identifies the two formulas for the
leading node coefficient. -/
theorem leading_pair (h : Certified N e R T) (hN : 1 ≤ N) (i j : ι) :
    edge e R 0 0 i j = e i * R 1 j i ∧ edge e R 0 0 i j = e j * R 1 i j :=
  ⟨leading h i j, (flag_symmetry h 0 0 hN i j).trans (leading h j i)⟩

/-- The inverse loop of any exact symplectic series is its signed metric adjoint. -/
theorem inverse_eq_adjoint (e : ι → K) (F : Matrix ι ι (PowerSeries K)) (he : ∀ i, e i ≠ 0)
    (hg : (F.map evalNegHom).transpose * metric e * F = metric e) :
    F⁻¹ = (diagonal (fun i ↦ C (e i))) * (F.map evalNegHom).transpose * metric e := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (metric e) F, hg, metric,
    diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← map_mul, mul_inv_cancel₀ (he i), map_one]

/-- Each inverse-loop leg is the signed transposed positive coefficient with its Euler factors. -/
theorem coeff_inverse (e : ι → K) (F : Matrix ι ι (PowerSeries K)) (he : ∀ i, e i ≠ 0)
    (hg : (F.map evalNegHom).transpose * metric e * F = metric e) (p : ℕ) (i k : ι) :
    coeff p (F⁻¹ i k) = e i * ((-1 : K)^p * coeff p (F k i)) * (e k)⁻¹ := by
  rw [inverse_eq_adjoint e F he hg, metric, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.map_apply, coeff_mul_C, coeff_C_mul]
  rw [evalNegHom, coeff_rescale]

/-- Through the checked order, the actual inverse of every extension of the positive
loop equals its signed adjoint. Higher coefficients of the extension are unrestricted. -/
theorem inverseCoeff_of_jet (h : Certified N e R T) (F : Matrix ι ι (PowerSeries K))
    (hF : ∀ a ≤ N, matrixCoeff F a = R a) (p : ℕ) (hp : p ≤ N) (i k : ι) :
    coeff p (F⁻¹ i k) = e i * ((-1 : K)^p * R p k i) * (e k)⁻¹ :=
  (laws h).inverseCoeff F ((hF 0 (Nat.zero_le _)).trans h.normalized) hF p hp i k

/-- For an arbitrary extension of a certified jet, its exact matrix inverse gives the
same sewing numerator through the submitted total order. -/
theorem numerator_eq_inverse_of_jet (h : Certified N e R T) (F : Matrix ι ι (PowerSeries K))
    (hF : ∀ a ≤ N, matrixCoeff F a = R a) (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    numerator e R p q i j = (if p + q = 0 ∧ i = j then e i else 0) -
      ∑ k, coeff p (F⁻¹ i k) * e k * coeff q (F⁻¹ j k) :=
  (laws h).numerator_eq_inverse F ((hF 0 (Nat.zero_le _)).trans h.normalized) hF p q hd i j

/-- The usual two inverse loops and inverse Euler metric give exactly the coefficient
computed from the positive loop. This identifies both ordered off-diagonal entries. -/
theorem numerator_eq_inverse (e : ι → K) (F : Matrix ι ι (PowerSeries K)) (he : ∀ i, e i ≠ 0)
    (hg : (F.map evalNegHom).transpose * metric e * F = metric e) (p q : ℕ) (i j : ι) :
    numerator e (matrixCoeff F) p q i j = (if p + q = 0 ∧ i = j then e i else 0) -
      ∑ k, coeff p (F⁻¹ i k) * e k * coeff q (F⁻¹ j k) := by
  unfold numerator
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_inverse e F he hg, coeff_inverse e F he hg, pow_add]
  simp only [matrixCoeff]
  field_simp [he k]

/-- For a full symplectic loop the sum of both flags times the constructed bivector
equals the inverse metric minus the complete transported inverse metric. -/
theorem sewing (e : ι → K) (F : Matrix ι ι (PowerSeries K)) (he : ∀ i, e i ≠ 0)
    (hR : matrixCoeff F 0 = 1) (hg : (F.map evalNegHom).transpose * metric e * F = metric e)
    (i j : ι) :
    flagSum K * series e (matrixCoeff F) i j =
      C (C (if i = j then e i else 0)) -
        ∑ k, C (C (e k)) * (PowerSeries.map C (F⁻¹ i k)) * C (F⁻¹ j k) := by
  ext p q
  have h := of_series (p + q) e F (unitTranslation F) he hR hg (unitTranslation_eq F hR)
  rw [division h p q le_rfl, numerator_eq_inverse e F he hg]
  simp only [map_sub, map_sum, coeff_mul_C, coeff_C_mul, coeff_map]
  congr 1
  · by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
      simp only [coeff_C, hp, hq, Nat.add_eq_zero_iff, eq_self, true_and, false_and, and_false,
        if_true, if_false, map_zero]
  · apply Finset.sum_congr rfl
    intro k _
    rw [← map_mul, coeff_C_mul, mul_comm (e k)]

end AxiomaticGW.GKM.GiventalEdge

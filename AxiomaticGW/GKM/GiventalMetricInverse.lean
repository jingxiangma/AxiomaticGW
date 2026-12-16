/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMetricEdge
public import AxiomaticGW.GKM.GiventalJetInverse

/-! # Signed inverse-loop coefficients over a commutative ring

Modulo each checked loop power, metric preservation identifies the inverse of
any normalized matrix extension with its signed metric adjoint. This applies
also to finite-energy rings with nilpotents.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalMetricEdge
open Matrix PowerSeries GiventalJet

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {g e : ι → K} {R : ℕ → Matrix ι ι K}

omit [DecidableEq ι] in
private theorem mul_right_congr {A B : Matrix ι ι (PowerSeries K)}
    (G : Matrix ι ι (PowerSeries K)) (n : ℕ)
    (h : ∀ a ≤ n, ∀ i j, coeff a (A i j) = coeff a (B i j)) (i j : ι) :
    coeff n ((A * G) i j) = coeff n ((B * G) i j) := by
  simp only [Matrix.mul_apply, map_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]

/-- The signed adjoint equals the actual inverse coefficient of every normalized
extension of the given finite matrix jet. -/
theorem Laws.inverseCoeff (h : Laws N g e R) (F : Matrix ι ι (PowerSeries K))
    (h₀ : matrixCoeff F 0 = 1) (hF : ∀ d ≤ N, matrixCoeff F d = R d)
    (p : ℕ) (hp : p ≤ N) (i k : ι) :
    coeff p (F⁻¹ i k) = e i * ((-1 : K)^p * R p k i) * g k := by
  let G := Matrix.diagonal (fun j ↦ C (g j))
  have hgram (d : ℕ) (hd : d ≤ p) (u v : ι) :
      coeff d (((F.map evalNegHom).transpose * G * F) u v) = coeff d (G u v) := by
    rw [show G = Matrix.diagonal (fun j ↦ C (g j)) from rfl, coeff_gram_diagonal]
    calc
      _ = ∑ a ∈ Finset.range (d + 1), ∑ l, (-1 : K)^a * R a l u * g l * R (d - a) l v := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [hF a (by omega), hF (d - a) (by omega)]
      _ = if d = 0 ∧ u = v then g u else 0 := h.symplectic ⟨d, by omega⟩ u v
      _ = _ := by
        by_cases huv : u = v
        · subst v
          simp only [diagonal_apply_eq, coeff_C, and_true]
        · simp only [diagonal_apply_ne _ huv, map_zero, huv, and_false, if_false]
  have hs := mul_right_congr F⁻¹ p hgram i k
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det F h₀), show
    G = Matrix.diagonal (fun j ↦ C (g j)) from rfl, Matrix.mul_diagonal,
    Matrix.transpose_apply, Matrix.map_apply, coeff_mul_C, Matrix.diagonal_mul,
    coeff_C_mul, evalNegHom, coeff_rescale] at hs
  change (-1 : K)^p * matrixCoeff F p k i * g k = _ at hs
  rw [hF p hp] at hs
  calc
    _ = e i * (g i * coeff p (F⁻¹ i k)) := by rw [← mul_assoc, h.reciprocal, one_mul]
    _ = _ := by rw [← hs]; simp only [mul_assoc]

/-- The sewing numerator uses the true inverse legs in the full available range,
even when the coefficient ring has nilpotents. -/
theorem Laws.numerator_eq_inverse (h : Laws N g e R) (F : Matrix ι ι (PowerSeries K))
    (h₀ : matrixCoeff F 0 = 1) (hF : ∀ d ≤ N, matrixCoeff F d = R d)
    (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    numerator g e R p q i j = (if p + q = 0 ∧ i = j then e i else 0) -
      ∑ k, coeff p (F⁻¹ i k) * e k * coeff q (F⁻¹ j k) := by
  unfold numerator
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.inverseCoeff F h₀ hF p (by omega) i k, h.inverseCoeff F h₀ hF q (by omega) j k, pow_add]
  calc
    _ = ((-1 : K)^p * (-1)^q * (e i * e j) * (R p k i * g k * R q k j)) *
        (e k * g k) := by rw [h.reciprocal, mul_one]
    _ = _ := by ring

end AxiomaticGW.GKM.GiventalMetricEdge

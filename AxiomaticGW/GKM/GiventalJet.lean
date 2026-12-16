/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.FixedPointAlgebra
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Finite Givental jets in a localized idempotent frame

States are columns in the ordered coordinate idempotents. Their Frobenius metric
is diagonal with entries `1 / euler i` and their unit is the column of ones.
A jet of order `N` checks opposite-parameter symplecticity through degree `N`
and the flat-unit equation through degree `N + 1`. The extra apparent coefficient
of the matrix in the latter equation multiplies the zero constant translation.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalJet

open Matrix PowerSeries

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Coefficient of the transported metric, with the sign on the transposed factor. -/
def gramCoeff (euler : ι → K) (R : ℕ → Matrix ι ι K) (n : ℕ) (i j : ι) : K :=
  ∑ a ∈ Finset.range (n + 1), ∑ k,
    (-1 : K)^a * R a k i * (euler k)⁻¹ * R (n - a) k j

/-- Coefficient of the image of the translated unit under the loop. -/
def translationCoeff {K : Type*} [Semiring K] (R : ℕ → Matrix ι ι K) (T : ℕ → ι → K)
    (n : ℕ) (i : ι) : K :=
  ∑ a ∈ Finset.range (n + 1), ∑ j, R a i j * T (n - a) j

/-- Right-hand side of the flat-unit equation, including the subtraction of the unit. -/
def translationRhs {K : Type*} [Ring K] (R : ℕ → Matrix ι ι K) : ℕ → ι → K
  | 0, _ => 0
  | n + 1, i => (∑ j, R n i j) - if n = 0 then 1 else 0

/-- Algebraic obligations for a matrix and translation in the specified frame. -/
structure Certified (N : ℕ) (euler : ι → K) (R : ℕ → Matrix ι ι K) (T : ℕ → ι → K) : Prop where
  /-- All reciprocal weights are defined on the localized fixed-point algebra. -/
  euler_ne : ∀ i, euler i ≠ 0
  /-- The positive loop group has identity constant coefficient. -/
  normalized : R 0 = 1
  /-- The metric is preserved modulo the loop parameter to power `N + 1`. -/
  symplectic : ∀ n : Fin (N + 1), ∀ i j, gramCoeff euler R n i j =
    if n.val = 0 ∧ i = j then (euler i)⁻¹ else 0
  /-- The translation is checked one order further, modulo the parameter to power `N + 2`. -/
  flatUnit : ∀ n : Fin (N + 2), ∀ i, translationCoeff R T n i = translationRhs R n i

/-- Matrix coefficients are extracted in the given ordered basis. -/
noncomputable def matrixCoeff {K : Type*} [Semiring K] (F : Matrix ι ι (PowerSeries K))
    (n : ℕ) : Matrix ι ι K :=
  fun i j ↦ coeff n (F i j)

/-- Coefficients of a state-valued formal series. -/
noncomputable def vectorCoeff {K : Type*} [Semiring K] (t : ι → PowerSeries K)
    (n : ℕ) (i : ι) : K := coeff n (t i)

/-- The constant formal metric of the given fixed-point Frobenius algebra. -/
noncomputable def metric (euler : ι → K) : Matrix ι ι (PowerSeries K) :=
  diagonal (fun i ↦ C ((euler i)⁻¹))

omit [Fintype ι] in
theorem metric_eq_frobenius (euler : ι → K) (h : ∀ i, euler i ≠ 0) :
    metric euler =
      (FixedPointAlgebra.metricMatrix (fun i ↦ Units.mk0 (euler i) (h i))).map C := by
  rw [FixedPointAlgebra.metricMatrix, Matrix.diagonal_map (map_zero _)]
  simp only [metric, Units.val_inv_eq_inv_val, Units.val_mk0]

/-- The finite entrywise convolution computes the coefficient of the full matrix product. -/
theorem coeff_gram_diagonal {K : Type*} [CommRing K] (w : ι → K)
    (F : Matrix ι ι (PowerSeries K)) (n : ℕ) (i j : ι) :
    coeff n (((F.map evalNegHom).transpose * diagonal (fun k ↦ C (w k)) * F) i j) =
      ∑ a ∈ Finset.range (n + 1), ∑ k,
        (-1 : K)^a * matrixCoeff F a k i * w k * matrixCoeff F (n - a) k j := by
  have product (f g : PowerSeries K) (w : K) :
      coeff n (evalNegHom f * C w * g) =
        ∑ a ∈ Finset.range (n + 1), (-1 : K)^a * coeff a f * w * coeff (n - a) g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mul_C, evalNegHom, coeff_rescale]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, map_sum, product,
    matrixCoeff]
  exact Finset.sum_comm

/-- Coefficients of the symplectic equation for reciprocal Euler weights. -/
theorem coeff_gram (euler : ι → K) (F : Matrix ι ι (PowerSeries K)) (n : ℕ) (i j : ι) :
    coeff n (((F.map evalNegHom).transpose * metric euler * F) i j) =
      gramCoeff euler (matrixCoeff F) n i j :=
  coeff_gram_diagonal (fun k ↦ (euler k)⁻¹) F n i j

omit [DecidableEq ι] in
/-- The tested translation coefficients come from the full matrix action on formal series. -/
theorem coeff_translation {K : Type*} [CommRing K] (F : Matrix ι ι (PowerSeries K))
    (t : ι → PowerSeries K) (n : ℕ) (i : ι) :
    coeff n ((F *ᵥ t) i) = translationCoeff (matrixCoeff F) (vectorCoeff t) n i := by
  simp only [Matrix.mulVec, dotProduct, map_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, translationCoeff, matrixCoeff, vectorCoeff]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem coeff_translationRhs {K : Type*} [CommRing K] (F : Matrix ι ι (PowerSeries K))
    (n : ℕ) (i : ι) :
    coeff n (X * ((F *ᵥ 1) i - 1)) = translationRhs (matrixCoeff F) n i := by
  cases n with
  | zero => exact coeff_zero_X_mul _
  | succ n => simp only [coeff_succ_X_mul, map_sub, Matrix.mulVec, dotProduct,
      Pi.one_apply, mul_one, map_sum, coeff_one, translationRhs, matrixCoeff]

omit [Fintype ι] in
private theorem coeff_metric (euler : ι → K) (n : ℕ) (i j : ι) :
    coeff n (metric euler i j) = if n = 0 ∧ i = j then (euler i)⁻¹ else 0 := by
  by_cases h : i = j
  · subst j
    simp only [metric, diagonal_apply_eq, coeff_C, and_true]
  · simp only [metric, diagonal_apply_ne _ h, map_zero, h, and_false, if_false]

private theorem trunc_eq_iff (n : ℕ) (f g : PowerSeries K) :
    trunc n f = trunc n g ↔ ∀ k : Fin n, coeff k f = coeff k g := by
  constructor
  · intro h k
    simpa only [coeff_trunc, if_pos k.isLt] using congrArg (Polynomial.coeff · k.val) h
  · intro h
    ext k
    by_cases hk : k < n
    · simpa only [coeff_trunc, if_pos hk] using h ⟨k, hk⟩
    · simp only [coeff_trunc, if_neg hk]

/-- The checked scalar equations are equivalent to the usual truncated formal-series identities. -/
theorem certified_iff_trunc (N : ℕ) (euler : ι → K) (F : Matrix ι ι (PowerSeries K))
    (t : ι → PowerSeries K) :
    Certified N euler (matrixCoeff F) (vectorCoeff t) ↔
      (∀ i, euler i ≠ 0) ∧ matrixCoeff F 0 = 1 ∧
      (∀ i j, trunc (N + 1) (((F.map evalNegHom).transpose * metric euler * F) i j) =
        trunc (N + 1) (metric euler i j)) ∧
      (∀ i, trunc (N + 2) ((F *ᵥ t) i) = trunc (N + 2) (X * ((F *ᵥ 1) i - 1))) := by
  simp only [trunc_eq_iff, coeff_gram, coeff_metric, coeff_translation, coeff_translationRhs]
  constructor
  · intro h
    exact ⟨h.euler_ne, h.normalized, fun i j n ↦ h.symplectic n i j, fun i n ↦ h.flatUnit n i⟩
  · rintro ⟨he, hR, hg, ht⟩
    exact ⟨he, hR, fun n i j ↦ hg i j n, fun n i ↦ ht i n⟩

/-- Every exact flat-unit symplectic loop gives a compatible jet at every order. -/
theorem of_series (N : ℕ) (euler : ι → K) (F : Matrix ι ι (PowerSeries K))
    (t : ι → PowerSeries K) (he : ∀ i, euler i ≠ 0) (hR : matrixCoeff F 0 = 1)
    (hg : (F.map evalNegHom).transpose * metric euler * F = metric euler)
    (ht : ∀ i, (F *ᵥ t) i = X * ((F *ᵥ 1) i - 1)) :
    Certified N euler (matrixCoeff F) (vectorCoeff t) :=
  (certified_iff_trunc N euler F t).mpr ⟨he, hR, by rw [hg]; exact fun _ _ ↦ rfl,
    fun i ↦ congrArg _ (ht i)⟩

/-- Certification at all finite orders recovers both identities of full formal power series. -/
theorem all_orders_iff (euler : ι → K) (F : Matrix ι ι (PowerSeries K)) (t : ι → PowerSeries K) :
    (∀ N, Certified N euler (matrixCoeff F) (vectorCoeff t)) ↔
      (∀ i, euler i ≠ 0) ∧ matrixCoeff F 0 = 1 ∧
      (F.map evalNegHom).transpose * metric euler * F = metric euler ∧
      (∀ i, (F *ᵥ t) i = X * ((F *ᵥ 1) i - 1)) := by
  constructor
  · intro h
    refine ⟨(h 0).euler_ne, (h 0).normalized, ?_, ?_⟩
    · funext i j
      apply PowerSeries.ext
      intro n
      rw [coeff_gram, coeff_metric]
      exact (h n).symplectic ⟨n, by omega⟩ i j
    · intro i
      apply PowerSeries.ext
      intro n
      rw [coeff_translation, coeff_translationRhs]
      exact (h n).flatUnit ⟨n, by omega⟩ i
  · rintro ⟨he, hR, hg, ht⟩ N
    exact of_series N euler F t he hR hg ht

private theorem translationCoeff_head {R : ℕ → Matrix ι ι K} (h : R 0 = 1)
    (T : ℕ → ι → K) (n : ℕ) (i : ι) :
    translationCoeff R T n i =
      (∑ a ∈ Finset.range n, ∑ j, R (a + 1) i j * T (n - (a + 1)) j) + T n i := by
  rw [translationCoeff, Finset.sum_range_succ', Nat.sub_zero, h]
  exact congrArg (_ + ·) (congrFun (Matrix.one_mulVec (T n)) i)

namespace Certified

variable {N : ℕ} {euler : ι → K} {R : ℕ → Matrix ι ι K} {T U : ℕ → ι → K}

/-- The unit insertion has zero constant and linear coefficients, even for order zero. -/
theorem translation_starts_at_two (h : Certified N euler R T) : T 0 = 0 ∧ T 1 = 0 := by
  have hzero : T 0 = 0 := by
    funext i
    have hi := h.flatUnit ⟨0, by omega⟩ i
    simpa only [translationCoeff_head h.normalized, Finset.range_zero, Finset.sum_empty,
      zero_add, translationRhs, Pi.zero_apply] using hi
  refine ⟨hzero, ?_⟩
  funext i
  have hi := h.flatUnit ⟨1, by omega⟩ i
  change translationCoeff R T 1 i = (∑ j, R 0 i j) - 1 at hi
  have row : (∑ j, R 0 i j) = 1 := by
    simpa only [h.normalized, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      using congrFun (Matrix.one_mulVec (1 : ι → K)) i
  simpa only [translationCoeff_head h.normalized, Finset.range_one, Finset.sum_singleton,
    zero_add, Nat.sub_self, hzero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, row,
    sub_self] using hi

/-- For a fixed normalized matrix jet, the flat-unit equation determines every submitted
translation coefficient through order `N + 1`. -/
theorem translation_unique (hT : Certified N euler R T) (hU : Certified N euler R U)
    (n : Fin (N + 2)) : T n = U n := by
  suffices ∀ m : ℕ, m < N + 2 → T m = U m from this n n.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    funext i
    have ht := (hT.flatUnit ⟨m, hm⟩ i).trans (hU.flatUnit ⟨m, hm⟩ i).symm
    rw [translationCoeff_head hT.normalized, translationCoeff_head hT.normalized] at ht
    have tail : (∑ a ∈ Finset.range m, ∑ j, R (a + 1) i j * T (m - (a + 1)) j) =
        ∑ a ∈ Finset.range m, ∑ j, R (a + 1) i j * U (m - (a + 1)) j := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [ih _ (by omega) (by omega)]
    exact add_left_cancel (tail ▸ ht)

/-- The two verified identities depend only on the submitted coefficients. In the last
translation convolution the unknown matrix term of degree `N + 1` multiplies `T 0 = 0`. -/
theorem of_agree (h : Certified N euler R T) {S : ℕ → Matrix ι ι K}
    (hR : ∀ n ≤ N, S n = R n) (hT : ∀ n ≤ N + 1, U n = T n) : Certified N euler S U := by
  refine ⟨h.euler_ne, (hR 0 (Nat.zero_le _)).trans h.normalized, ?_, ?_⟩
  · intro n i j
    rw [← h.symplectic n i j]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hn := n.isLt
    rw [hR a (by omega), hR (n - a) (by omega)]
  · intro n i
    have hn := n.isLt
    have lhs : translationCoeff S U n i = translationCoeff R T n i := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [hT (n - a) (by omega)]
      by_cases haN : a ≤ N
      · rw [hR a haN]
      · have heq : a = n.val := by omega
        rw [heq, Nat.sub_self, h.translation_starts_at_two.1]
        simp only [Pi.zero_apply, mul_zero]
    rw [lhs, h.flatUnit]
    cases hm : n.val with
    | zero => rfl
    | succ m => simp only [translationRhs, hR m (by omega)]

/-- The series represented by a submitted matrix coefficient table. -/
noncomputable def matrixSeries {K : Type*} [Semiring K] (S : ℕ → Matrix ι ι K) :
    Matrix ι ι (PowerSeries K) :=
  fun i j ↦ PowerSeries.mk (fun n ↦ S n i j)

/-- The series represented by the submitted translation columns. -/
noncomputable def vectorSeries {K : Type*} [Semiring K] (U : ℕ → ι → K) (i : ι) : PowerSeries K :=
  PowerSeries.mk (fun n ↦ U n i)

/-- The entries of any accepted packet yield the two usual truncated loop equations. -/
theorem series_laws (h : Certified N euler R T) :
    (∀ i j, trunc (N + 1)
        ((((matrixSeries R).map evalNegHom).transpose * metric euler * matrixSeries R) i j) =
        trunc (N + 1) (metric euler i j)) ∧
      (∀ i, trunc (N + 2) ((matrixSeries R *ᵥ vectorSeries T) i) =
        trunc (N + 2) (X * ((matrixSeries R *ᵥ 1) i - 1))) := by
  apply ((certified_iff_trunc N euler (matrixSeries R) (vectorSeries T)).mp _).2.2
  apply h.of_agree <;> intros <;> funext <;>
    simp only [matrixCoeff, matrixSeries, vectorCoeff, vectorSeries, coeff_mk]

end Certified

end AxiomaticGW.GKM.GiventalJet

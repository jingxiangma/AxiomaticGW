/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFactors

/-! # Cubic Bernoulli factors on unmarked genus-two graphs

The degree-three translation profiles in order are κ₃, κ₁κ₂ and κ₁³.
One, two and three forgotten markings have different multiplicities in these
profiles. The computation retains both mixed orders and each factorial.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoFactors
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open GiventalGraphAction (factors kappaDegree)
open ClassicalBernoulliLoop (certifiedJet)
open GenusTwoClassicalCubic (cubicLog vertex flag)

private def profile : Fin 3 → Multiset ℕ := ![↑[3], ↑[1, 2], ↑[1, 1, 1]]

private def count (j : Fin 3) {m : ℕ} (f : Fin m → Fin 3) : ℕ :=
  let b := List.ofFn (fun k ↦ (f k).val + 1)
  (ForgottenCotangentProducts.terms b).countP fun l ↦
    decide ((l : Multiset ℕ) = profile j)

private theorem none_count : ∀ (j : Fin 3) (f : Fin 0 → Fin 3), count j f = 0 := by
  decide +kernel

private theorem single_count : ∀ (j : Fin 3) (f : Fin 1 → Fin 3),
    count j f = if f = ![2] then ![1, 0, 0] j else 0 := by
  decide +kernel

private theorem pair_count : ∀ (j : Fin 3) (f : Fin 2 → Fin 3),
    count j f = (if f = ![0, 1] then ![1, 1, 0] j else 0) +
      (if f = ![1, 0] then ![1, 1, 0] j else 0) := by
  decide +kernel

private theorem triple_count : ∀ (j : Fin 3) (f : Fin 3 → Fin 3),
    count j f = if f = ![0, 0, 0] then ![2, 3, 1] j else 0 := by
  decide +kernel

private theorem from_count {K I : Type*} [CommRing K] [Algebra ℚ K] (T : ℕ → I → K)
    (i : I) (κ : ℕ+ →₀ ℕ) (hd : kappaDegree κ = 3) (j : Fin 3)
    (hs : κ.toMultiset.map (fun x : ℕ+ ↦ (x : ℕ)) = profile j) :
    GiventalGraphAction.translation T i κ =
      (![1, 0, 0] j : K) * T 4 i + (![1, 1, 0] j : K) * T 2 i * T 3 i +
        (![2, 3, 1] j : K) * T 2 i ^ 3 * algebraMap ℚ K (6 : ℚ)⁻¹ := by
  unfold GiventalGraphAction.translation
  rw [hd]
  simp only [hs]
  let term (m : ℕ) := (algebraMap ℚ K (m.factorial : ℚ)⁻¹) *
    ∑ f : Fin m → Fin 3, (count j f : K) * ∏ l, T ((f l).val + 2) i
  change (∑ m : Fin 4, term m.val) = _
  rw [Fin.sum_univ_four]
  change term 0 + term 1 + term 2 + term 3 = _
  simp only [term, none_count, single_count, pair_count, triple_count, Nat.cast_add, Nat.cast_ite,
    Nat.cast_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero,
    Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three]
  have half : 2 * algebraMap ℚ K (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  fin_cases j <;> norm_num [Nat.factorial, Matrix.cons_val_two]
  · linear_combination T 2 i * T 3 i * half
  · linear_combination T 2 i * T 3 i * half
  · ring

/-- The three degree-three coefficients of a general translation over a rational
algebra, including dual numbers. The cubic term counts merges with multiplicities
two, three and one, divided by the factorial of the three forgotten marks. -/
theorem cubic_coefficients {K I : Type*} [CommRing K] [Algebra ℚ K] (T : ℕ → I → K)
    (i : I) :
    let u := T 2 i ^ 3 * algebraMap ℚ K (6 : ℚ)⁻¹
    GiventalGraphAction.translation T i (Finsupp.single 3 1) =
        T 4 i + T 2 i * T 3 i + 2 * u ∧
    GiventalGraphAction.translation T i (Finsupp.single 1 1 + Finsupp.single 2 1) =
        T 2 i * T 3 i + 3 * u ∧
    GiventalGraphAction.translation T i (Finsupp.single 1 3) = u := by
  have hd (a : ℕ+) (n : ℕ) : kappaDegree (Finsupp.single a n) = (a : ℕ) * n :=
    Finsupp.sum_single_index (Nat.mul_zero _)
  have hm : kappaDegree (Finsupp.single 1 1 + Finsupp.single 2 1) = 3 := by
    rw [kappaDegree, Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _)
      (fun _ _ _ ↦ Nat.mul_add ..)]
    exact congrArg₂ (· + ·) (hd 1 1) (hd 2 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [from_count _ _ _ (hd 3 1) 0 (by rw [Finsupp.toMultiset_single]; rfl)]
    simp only [Matrix.cons_val_zero, one_mul, mul_assoc]
  · rw [from_count _ _ _ hm 1 (by
      rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Finsupp.toMultiset_single]
      rfl)]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add, one_mul, mul_assoc]
  · rw [from_count _ _ _ (hd 1 3) 2 (by rw [Finsupp.toMultiset_single]; rfl)]
    norm_num [Matrix.cons_val_two]

/-- Every degree-three kappa monomial is a single, a mixed pair or a cube. -/
theorem cubic_profiles (κ : ℕ+ →₀ ℕ) (hd : kappaDegree κ = 3) :
    κ = Finsupp.single 3 1 ∨ κ = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      κ = Finsupp.single 1 3 := by
  have hx : κ ≠ 0 := by
    rintro rfl
    simp only [kappaDegree, Finsupp.sum_zero_index, Nat.zero_ne_add_one] at hd
  obtain ⟨d, hm⟩ := Finsupp.support_nonempty_iff.mpr hx
  have h₁ : Finsupp.single d 1 ≤ κ :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
  obtain ⟨α, rfl⟩ := exists_add_of_le h₁
  have single (a : ℕ+) (n : ℕ) :
      kappaDegree (Finsupp.single a n) = (a : ℕ) * n :=
    Finsupp.sum_single_index (Nat.mul_zero _)
  have h : kappaDegree (Finsupp.single d 1 + α) = (d : ℕ) + kappaDegree α := by
    rw [kappaDegree, Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _)
      (fun _ _ _ ↦ Nat.mul_add ..)]
    exact congrArg (· + kappaDegree α) ((single d 1).trans (Nat.mul_one _))
  rw [h] at hd
  have hdpos := d.pos
  rcases EllipticPairTopFactors.kappa_profiles α (by omega) with rfl | rfl | rfl | rfl
  · left
    simp only [kappaDegree, Finsupp.sum_zero_index, add_zero] at hd
    rw [add_zero, show d = 3 from Subtype.ext hd]
  · right; left
    rw [single] at hd
    change (d : ℕ) + 1 * 1 = 3 at hd
    rw [show d = 2 from Subtype.ext (by change (d : ℕ) = 2; omega), add_comm]
  · right; right
    rw [single] at hd
    change (d : ℕ) + 1 * 2 = 3 at hd
    rw [show d = 1 from Subtype.ext (by change (d : ℕ) = 1; omega), ← Finsupp.single_add]
  · right; left
    rw [single] at hd
    change (d : ℕ) + 2 * 1 = 3 at hd
    rw [show d = 1 from Subtype.ext (by change (d : ℕ) = 1; omega)]

variable (X : SurfaceTarget)

/-- The actual ordered translation sum gives the coefficients of
`exp(b κ₁ + c κ₃)` through codimension three. -/
theorem translation_eq (i : Index X) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 3) :
    GiventalGraphAction.translation (GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X))
        i κ = vertex (diagonal X i) (cubicLog X i) (κ 1, κ 2, κ 3) := by
  rcases Nat.lt_or_eq_of_le hκ with h | hd
  · have h₂ : kappaDegree κ ≤ 2 := by omega
    rw [EllipticPairTopFactors.translation_eq X i κ h₂]
    rcases EllipticPairTopFactors.kappa_profiles κ h₂ with rfl | rfl | rfl | rfl <;>
      simp +decide only [Finsupp.zero_apply, Finsupp.single_apply, ↓reduceIte,
        GenusTwoClassicalQuadratic.translation, vertex]
  obtain ⟨single, pair, cube⟩ := cubic_coefficients
    (GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X)) i
  rcases cubic_profiles κ hd with rfl | rfl | rfl
  case' inr.inl => rw [single]
  case' inr.inr.inl => rw [pair]
  case' inr.inr.inr => rw [cube]
  all_goals
    norm_num [GiventalJet.vectorCoeff, GenusTwoClassicalCubic.quartic_translation,
      (ClassicalBernoulliLoop.translation_coefficients X i).2.2,
      ClassicalBernoulliLoop.cubic_translation, Finsupp.single_apply, Matrix.cons_val_two,
      vertex]
  all_goals ring

/-- The actual vertex factor in genus `g`, with its inverse norm and
all seven admissible kappa profiles through codimension three. -/
theorem vertex_eq (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 3) :
    (factors (certifiedJet X 3)).vertex i g κ =
      ((request X).euler i)⁻¹ * (request X).euler i ^ g *
        vertex (diagonal X i) (cubicLog X i) (κ 1, κ 2, κ 3) := by
  simp only [factors, translation_eq X i κ hκ]

private theorem entry (k : ℕ) (i j : Index X) :
    GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j =
      if i = j then PowerSeries.coeff k (ClassicalBernoulliLoop.entry X i) else 0 := by
  simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply,
    apply_ite (PowerSeries.coeff _), map_zero]

/-- An edge forces equal colors. Its two ordered powers give the cubic flag
polynomial, including the negative cubic logarithm on the mixed term. -/
theorem edge_eq (p q : ℕ) (hpq : p + q ≤ 2) (i j : Index X) :
    (factors (certifiedJet X 3)).edge p q i j =
      if i = j then flag ((request X).euler i) (diagonal X i) (cubicLog X i) (p, q)
      else 0 := by
  simp only [factors, GiventalEdge.edge, GiventalEdge.numerator, entry,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst j
    simp only [if_true, and_true]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
        (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
    all_goals
      norm_num [flag, Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ClassicalBernoulliLoop.constant_entry, ClassicalBernoulliLoop.linear_entry,
        ClassicalBernoulliLoop.quadratic_entry, GenusTwoClassicalCubic.cubic_entry]
      field_simp [(certifiedJet X 3).euler_ne i] <;> ring
  · simp only [hij, and_false, if_false, mul_zero, sub_zero, Finset.sum_const_zero]

end AxiomaticGW.GKM.UnmarkedGenusTwoFactors

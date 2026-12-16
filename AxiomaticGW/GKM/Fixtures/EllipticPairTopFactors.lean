/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet
public import AxiomaticGW.GKM.Fixtures.ClassicalQuadraticFactors
public import AxiomaticGW.GKM.GiventalGraphAction

/-! # Evaluating the quadratic Bernoulli graph factors

For the actual certified jet the inverse leg acts diagonally. An edge forces
its two colors to agree, with a negative quadratic correction at either flag.
The two possible sources of a single κ₂ at a vertex cancel exactly.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopFactors
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open GiventalGraphAction (factors kappaDegree)
open ClassicalBernoulliLoop (certifiedJet)
open GenusTwoClassicalQuadratic (leg flag translation)

variable (X : SurfaceTarget)

private theorem entry (k : ℕ) (i j : Index X) :
    GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j =
      if i = j then PowerSeries.coeff k (ClassicalBernoulliLoop.entry X i) else 0 := by
  simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply,
    apply_ite (PowerSeries.coeff _), map_zero]

/-- The inverse loop on an arbitrary external state through degree two. -/
theorem leg_eq (k : ℕ) (hk : k ≤ 2) (i : Index X) (v : Index X → Coefficient) :
    (factors (certifiedJet X 2)).leg k i v = v i * leg (diagonal X i) k := by
  simp only [factors, GiventalGraphAction.leg, entry, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_right_comm _ _ ((request X).euler i)⁻¹,
    mul_inv_cancel₀ ((certifiedJet X 2).euler_ne i), one_mul, mul_comm _ (v i)]
  interval_cases k <;>
    simp only [leg, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ClassicalBernoulliLoop.constant_entry, pow_one, neg_one_mul,
      ClassicalBernoulliLoop.linear_entry, neg_one_sq, ClassicalBernoulliLoop.quadratic_entry]

private theorem edge_axis (p : ℕ) (hp : p ≤ 1) (i j : Index X) :
    (factors (certifiedJet X 2)).edge p 0 i j =
      if i = j then flag ((request X).euler i) (diagonal X i) (p, 0) else 0 := by
  simp only [factors, GiventalEdge.axis_right, GiventalEdge.numerator, Nat.add_zero,
    Nat.succ_ne_zero, false_and, if_false, zero_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, entry,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, ClassicalBernoulliLoop.constant_entry]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    interval_cases p <;>
      simp only [flag, Nat.reduceAdd, ClassicalBernoulliLoop.linear_entry,
        ClassicalBernoulliLoop.quadratic_entry] <;>
      field_simp [(certifiedJet X 2).euler_ne i]
  · rw [if_neg hij, if_neg (Ne.symm hij), zero_mul, mul_zero, neg_zero]

/-- Both ordered first flag corrections agree. All mixed-color edges vanish. -/
theorem edge_eq (p q : ℕ) (hpq : p + q ≤ 1) (i j : Index X) :
    (factors (certifiedJet X 2)).edge p q i j =
      if i = j then flag ((request X).euler i) (diagonal X i) (p, q) else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact edge_axis X p hpq i j
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by omega
  rw [(factors (certifiedJet X 2)).swap _ _ (by decide), edge_axis X 1 le_rfl]
  by_cases hij : i = j
  · subst j
    rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]

/-- Exhaust the four monomials of kappa degree at most two, without
assuming any form of the finite support at the outset. -/
theorem kappa_profiles (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 2) :
    κ = 0 ∨ κ = Finsupp.single 1 1 ∨ κ = Finsupp.single 1 2 ∨ κ = Finsupp.single 2 1 := by
  have supp : κ = Finsupp.single 1 (κ 1) + Finsupp.single 2 (κ 2) := by
    ext d
    by_cases h₁ : d = 1
    · subst d
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2), add_zero]
    by_cases h₂ : d = 2
    · subst d
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ+) ≠ 1), zero_add]
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂,
      zero_add]
    by_contra hd
    have hb : (d : ℕ) * κ d ≤ kappaDegree κ :=
      Finset.single_le_sum (f := fun x : ℕ+ ↦ (x : ℕ) * κ x) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hd)
    have := (Nat.le_mul_of_pos_right (d : ℕ) (Nat.pos_of_ne_zero hd)).trans (hb.trans hκ)
    have hp := d.pos
    obtain hd₁ | hd₂ : (d : ℕ) = 1 ∨ (d : ℕ) = 2 := by omega
    · exact h₁ (Subtype.ext hd₁)
    · exact h₂ (Subtype.ext hd₂)
  rw [supp] at hκ
  have hs (a : ℕ+) (n : ℕ) :
      (Finsupp.single a n).sum (fun (x : ℕ+) (m : ℕ) ↦ (x : ℕ) * m) = (a : ℕ) * n :=
    Finsupp.sum_single_index (Nat.mul_zero _)
  simp only [kappaDegree, Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _)
    (fun _ _ _ ↦ Nat.mul_add ..), hs] at hκ
  change 1 * κ 1 + 2 * κ 2 ≤ 2 at hκ
  rw [supp]
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ :
      (κ 1 = 0 ∧ κ 2 = 0) ∨ (κ 1 = 1 ∧ κ 2 = 0) ∨
      (κ 1 = 2 ∧ κ 2 = 0) ∨ (κ 1 = 0 ∧ κ 2 = 1) := by omega
  all_goals simp only [h, h', Finsupp.single_zero, add_zero, zero_add,
    true_or, or_true]

private theorem sum_one {K : Type*} [AddCommMonoid K] (f : (Fin 1 → Fin 2) → K) :
    ∑ x, f x = f ![0] + f ![1] := by
  rw [show (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} by decide +kernel,
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]

private theorem sum_two {K : Type*} [AddCommMonoid K] (f : (Fin 2 → Fin 2) → K) :
    ∑ x, f x = f ![0, 0] + (f ![0, 1] + (f ![1, 0] + f ![1, 1])) := by
  rw [show (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide +kernel,
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton]

private theorem quadratic_translation {K I : Type*} [Field K] [Algebra ℚ K] (T : ℕ → I → K)
    (i : I) (κ : ℕ+ →₀ ℕ) (hk : κ = Finsupp.single 1 2 ∨ κ = Finsupp.single 2 1) :
    GiventalGraphAction.translation T i κ = (if κ 2 = 1 then T 3 i else 0) + T 2 i ^ 2 / 2 := by
  -- Both profiles have degree two. Enumerating the zero, one and two
  -- forgotten marks then reduces every multiset comparison to a closed test.
  have hd : kappaDegree κ = 2 := by
    rcases hk with rfl | rfl <;> simp [kappaDegree]
  unfold GiventalGraphAction.translation
  rw [hd, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.isValue, Fin.val_two,
    Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, Fin.default_eq_zero,
    List.ofFn_succ, List.ofFn_zero]
  erw [sum_one, sum_two, Fin.prod_univ_two]
  rcases hk with rfl | rfl <;>
    simp +decide [Finsupp.toMultiset_single, ForgottenCotangentProducts.terms,
      ForgottenCotangentProducts.merge, Nat.factorial] <;> ring

/-- The actual jet translation, including the merged term from forgetting
two squares. This term cancels the negative cubic insertion for κ₂. -/
theorem translation_eq (i : Index X) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 2) :
    GiventalGraphAction.translation (GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X))
        i κ = translation (diagonal X i) (κ 1, κ 2) := by
  rcases kappa_profiles κ hκ with rfl | rfl | hk
  · rw [GiventalGraphAction.translation_zero]
    rfl
  · rw [GiventalGraphAction.translation_single_one]
    simpa +decide only [GiventalJet.vectorCoeff, Finsupp.single_apply, ↓reduceIte,
      translation] using (ClassicalBernoulliLoop.translation_coefficients X i).2.2
  rw [quadratic_translation _ _ _ hk]
  rcases hk with rfl | rfl <;>
    simp +decide only [GiventalJet.vectorCoeff, ClassicalBernoulliLoop.cubic_translation,
      (ClassicalBernoulliLoop.translation_coefficients X i).2.2, Finsupp.single_apply,
      ↓reduceIte, translation, neg_add_cancel, zero_add]

/-- The handle normalization and all four possible vertex profiles. -/
theorem vertex_eq (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 2) :
    (factors (certifiedJet X 2)).vertex i g κ =
      ((request X).euler i)⁻¹ * (request X).euler i ^ g *
        translation (diagonal X i) (κ 1, κ 2) := by
  simp only [factors, translation_eq X i κ hκ]

end AxiomaticGW.GKM.EllipticPairTopFactors

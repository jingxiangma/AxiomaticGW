/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum
import Mathlib.Tactic.LinearCombination

/-! # Two forgotten translation markings

The collision on a single vertex contributes to κ₂. The two distinct
marks contribute to κ₁². These calculations take place over an arbitrary
rational algebra, including a ring of truncated Novikov series.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow.QuadraticContraction

open GiventalGraphAction (kappaDegree)

/-- The collision and the split pair have the same symmetry factor.
Thus a mass `m` on the split term gives square coefficient `(1+m)/2`,
expressed without division in the target ring. -/
theorem translated_pair {K ι : Type*} [CommRing K] [Algebra ℚ K]
    (m n : K) (hm : 1 + m = 2 * n) (T : ℕ → ι → K) (i : ι) :
    GiventalGraphAction.translation T i (Finsupp.single 2 1) +
      m * GiventalGraphAction.translation T i (Finsupp.single 1 2) =
      T 3 i + n * T 2 i ^ 2 := by
  have hd (a : ℕ+) (n : ℕ) : kappaDegree (Finsupp.single a n) = (a : ℕ) * n :=
    Finsupp.sum_single_index (Nat.mul_zero _)
  have h₂ : kappaDegree (Finsupp.single 2 1) = 2 := hd 2 1
  have h₁ : kappaDegree (Finsupp.single 1 2) = 2 := hd 1 2
  have one : (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} := by decide +kernel
  have two : (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide +kernel
  have sum_one (f : (Fin 1 → Fin 2) → K) : ∑ x, f x = f ![0] + f ![1] := by
    rw [one, Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  have sum_two (f : (Fin 2 → Fin 2) → K) :
      ∑ x, f x = f ![0, 0] + (f ![0, 1] + (f ![1, 0] + f ![1, 1])) := by
    rw [two, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
      Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
  have half : 2 * algebraMap ℚ K (2 : ℚ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  unfold GiventalGraphAction.translation
  rw [h₂, h₁, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.isValue, Fin.val_two,
    Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, Fin.default_eq_zero,
    List.ofFn_succ, List.ofFn_zero]
  -- The two labelled squares yield both the split and the merged profile.
  -- Their factor 1/2 is rational even though the target need not be a field.
  erw [sum_one, sum_two, sum_one, sum_two, Fin.prod_univ_two]
  simp +decide [Finsupp.toMultiset_single,
    ForgottenCotangentProducts.terms, ForgottenCotangentProducts.merge, Nat.factorial]
  linear_combination n * T 2 i ^ 2 * half + algebraMap ℚ K (2 : ℚ)⁻¹ * T 2 i ^ 2 * hm

end AxiomaticGW.GKM.PrimitiveNovikovWindow.QuadraticContraction

namespace AxiomaticGW.GKM.GiventalGraphAction

open PrimitiveNovikovWindow.QuadraticContraction (translated_pair)

/-- The raw κ₁² coefficient comes entirely from the two distinct markings. -/
theorem translation_square {A ι : Type*} [CommRing A] [Algebra ℚ A]
    (T : ℕ → ι → A) (i : ι) :
    2 * translation T i (Finsupp.single 1 2) = T 2 i ^ 2 := by
  linear_combination translated_pair (3 : A) 2 (by ring) T i -
    translated_pair (1 : A) 1 (by ring) T i

end AxiomaticGW.GKM.GiventalGraphAction

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTranslationSplitting
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Factorials of ordered translation markings at a separating boundary

The input word is ordered before choosing a component for each mark. When all words
are summed, two fixed component words of lengths `i` and `j` occur once per shuffle.
This gives the reciprocal factorials of the two components in the translated action.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslationFactorial
open GiventalTranslationSplitting

variable {A α β : Type*} [CommRing A] [Fintype α] (b : α → β) (w : α → A)

private def words (n : ℕ) (F : List β → A) : A :=
  ∑ x : Fin n → α, (∏ j, w (x j)) * F (List.ofFn (fun j ↦ b (x j)))

private def components (i j : ℕ) (F : List β → List β → A) : A :=
  words b w i (fun l ↦ words b w j (F l))

private def placed (F : List β → List β → A) (l : List β) : A :=
  ((placements l).map (fun p ↦ F p.1 p.2)).sum

private theorem words_zero (F : List β → A) : words b w 0 F = F [] := by
  simp only [words, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.prod_empty, List.ofFn_zero, one_mul]

private theorem words_succ (n : ℕ) (F : List β → A) :
    words b w (n + 1) F = ∑ a, w a * words b w n (fun l ↦ F (b a :: l)) := by
  classical
  unfold words
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (∏ j, w (Fin.cons (α := fun _ ↦ α) a x j)) *
    F (List.ofFn fun j ↦ b (Fin.cons (α := fun _ ↦ α) a x j)) = _
  rw [Fin.prod_univ_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

private theorem words_add (n : ℕ) (f g : List β → A) :
    words b w n (fun l ↦ f l + g l) = words b w n f + words b w n g := by
  simp only [words, mul_add, Finset.sum_add_distrib]

private theorem switch {γ δ : Type*} (s : Finset γ) (t : Finset δ) (f : γ → A) (g : δ → A)
    (v : γ → δ → A) :
    (∑ x ∈ s, f x * ∑ y ∈ t, g y * v x y) = ∑ y ∈ t, g y * ∑ x ∈ s, f x * v x y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

private theorem components_succ_left (i j : ℕ) (F : List β → List β → A) :
    components b w (i + 1) j F =
      ∑ a, w a * components b w i j (fun l r ↦ F (b a :: l) r) :=
  words_succ b w _ _

private theorem components_succ_right (i j : ℕ) (F : List β → List β → A) :
    components b w i (j + 1) F =
      ∑ a, w a * components b w i j (fun l r ↦ F l (b a :: r)) := by
  unfold components
  simp_rw [words_succ b w j]
  unfold words
  exact switch _ _ _ _ _

private theorem placed_cons (a : β) (l : List β) (F : List β → List β → A) :
    placed F (a :: l) =
      placed (fun x y ↦ F (a :: x) y) l + placed (fun x y ↦ F x (a :: y)) l := by
  simp only [placed, placements, List.map_append, List.sum_append, List.map_map, Function.comp_def]

private theorem binomial (m : ℕ) (F : List β → List β → A) :
    words b w m (placed F) =
      ∑ ij ∈ Finset.antidiagonal m, (m.choose ij.1 : A) * components b w ij.1 ij.2 F := by
  induction m generalizing F with
  | zero =>
    simp only [words_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, one_mul, components, placed, placements, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
  | succ m ih =>
    rw [words_succ, Finset.sum_antidiagonal_choose_succ_mul (fun i j ↦ components b w i j F) m]
    simp_rw [placed_cons, words_add, mul_add, ih]
    rw [Finset.sum_add_distrib, add_comm]
    apply congrArg₂ (· + ·)
    · rw [switch]
      apply Finset.sum_congr rfl
      intro ij _
      rw [components_succ_right]
    · rw [switch]
      apply Finset.sum_congr rfl
      intro ij hij
      have h : m.choose ij.1 = m.choose ij.2 := by
        rw [← Finset.mem_antidiagonal.mp hij]
        exact Nat.choose_symm_add
      rw [h, components_succ_left]

private theorem factorial_ratio {m i j : ℕ} (h : i + j = m) :
    (m.factorial : ℚ)⁻¹ * (m.choose i : ℚ) = (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  subst m
  have hf : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hij : ((i + j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i + j)
  field_simp
  exact hf

variable [Algebra ℚ A]

/-- Summing all labelled inputs and all binary placements with their original factorial
equals the sum over independently ordered component words, each with its own factorial.
Indices can have equal images under `b`, and the component expression can depend on the
order of every mark. -/
theorem weighted_placements (m : ℕ) (b : α → β) (w : α → A) (F : List β → List β → A) :
    algebraMap ℚ A (m.factorial : ℚ)⁻¹ *
      ∑ x : Fin m → α, (∏ j, w (x j)) *
        ((placements (List.ofFn (fun j ↦ b (x j)))).map (fun p ↦ F p.1 p.2)).sum =
    ∑ ij ∈ Finset.antidiagonal m,
      (algebraMap ℚ A (ij.1.factorial : ℚ)⁻¹ * algebraMap ℚ A (ij.2.factorial : ℚ)⁻¹) *
        ∑ x : Fin ij.1 → α, ∑ y : Fin ij.2 → α,
          ((∏ j, w (x j)) * (∏ j, w (y j))) *
            F (List.ofFn (fun j ↦ b (x j))) (List.ofFn (fun j ↦ b (y j))) := by
  classical
  change _ * words b w m (placed F) = _
  rw [binomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have hr := congrArg (algebraMap ℚ A) (factorial_ratio (Finset.mem_antidiagonal.mp hij))
  simp only [map_mul, map_natCast] at hr
  rw [← mul_assoc, hr]
  congr 1
  simp only [components, words, Finset.mul_sum, mul_assoc]

end AxiomaticGW.GKM.GiventalTranslationFactorial

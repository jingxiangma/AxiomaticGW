/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedFlags
import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicTranslation

/-! # The two smoothing factors on a one-marked genus-two vertex

In slot 5 both flags are forgotten. Two positive powers give the product
of the two κ classes and the merged index. In slot 6 the first flag
is the retained marking. A positive power of the new flag kills the
section correction, while an undecorated flag contributes the section.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedKappa

open EquivariantCoefficients HirzebruchTwoMarkedFlags
open HirzebruchTwoWindow (TwoFlagLaws)
open GenusTwoLocalizationClass (stable)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C) (H : TwoFlagLaws U P)

local notation "s₁" => stable 1
local notation "s₂" => StableArity.option (stable 1)
local notation "s₃" => StableArity.option (StableArity.option (stable 1))
local notation "π₁" => U.push 2 _ s₁
local notation "π₂" => U.push 2 _ s₂
local notation "ψ" => P.psi 2 _ s₁ 0
local notation "κ" => P.kappa U 2 _ s₁
local notation "o" => P.psi 2 _ s₂ (some 0)
local notation "y" => P.psi 2 _ s₂ none
local notation "a" => P.psi 2 _ s₃ (some none)
local notation "b" => P.psi 2 _ s₃ none

/-- A single forgotten flag must have positive power to contribute. -/
def single : ℕ → C.H 2 (Fin 1)
  | 0 => 0
  | k+1 => κ k

/-- The coefficients with two forgotten flags, including both section terms. -/
def center : ℕ → ℕ → C.H 2 (Fin 1)
  | 0, 0 => 0
  | 0, j+1 => single U P j
  | i+1, 0 => single U P i
  | i+1, j+1 => κ i * κ j + κ (i+j)

/-- The coefficients when the first flag survives as the original marking. -/
def leaf : ℕ → ℕ → C.H 2 (Fin 1)
  | 0, 0 => 0
  | i+1, 0 => ψ ^ i
  | i, j+1 => ψ ^ i * κ j

/-- The positive-power case is the defining pushforward of κ, including κ₀. -/
theorem push_single (i : ℕ) : π₁ (y ^ i) = single U P i := by
  cases i
  · rw [pow_zero, U.push_eq_zero_of_degree_zero _ _ _ _ SetLike.GradedOne.one_mem, single]
  · rfl

include H in
/-- Contract both auxiliary flags, in the order used in slot 5. -/
theorem push_center (i j : ℕ) : π₁ (π₂ (a ^ i * b ^ j)) = center U P i j := by
  match i, j with
  | 0, 0 =>
    rw [pow_zero, pow_zero, mul_one, U.push_eq_zero_of_degree_zero _ _ _
      _ SetLike.GradedOne.one_mem, map_zero, center]
  | 0, j+1 =>
    have h := sub_eq_iff_eq_add.mp (H.Q.forget_kappa H.irr P H.K H.hK H.T 2 _ s₁ j).symm
    rw [pow_zero, one_mul]
    change π₁ (P.kappa U 2 _ s₂ j) = _
    rw [h, map_add, ← mul_one (C.forget 2 _ s₁ _), U.projection_formula,
      U.push_eq_zero_of_degree_zero _ _ _ _ SetLike.GradedOne.one_mem, mul_zero, zero_add,
      push_single, center]
  | i+1, 0 =>
    rw [pow_zero, mul_one, push_old U P H s₂ none (section_two U P H), push_single, center]
  | i+1, j+1 =>
    rw [GenusTwoClassicalCubic.two_translations U H.sep H.irr P H.K H.Q H.hK H.T 2 _ s₁,
      mul_comm, Nat.add_comm j i, center]

include H in
/-- Contract the new flag while retaining the original marking in slot 6. -/
theorem push_leaf (i j : ℕ) : π₁ (o ^ i * y ^ j) = leaf U P i j := by
  match i, j with
  | 0, 0 =>
    rw [pow_zero, pow_zero, mul_one, U.push_eq_zero_of_degree_zero _ _ _
      _ SetLike.GradedOne.one_mem, leaf]
  | i+1, 0 => rw [pow_zero, mul_one, push_old U P H s₁ 0 (section_one U P H), leaf]
  | 0, j+1 => rw [pow_zero, one_mul, push_single, single, leaf, pow_zero, one_mul]
  | i+1, j+1 =>
    have h := GenusTwoClassicalCubic.push_retained U H.sep H.irr P H.K H.hK H.T 2 _ s₁ 0 i j 1
    simp only [mul_one] at h
    rw [h, push_single, single, leaf]

/-- The degree-`n` class in slot 5. The `n+1` merged indices and two
section terms all give the same κ class. -/
def centerLayer (n : ℕ) : C.H 2 (Fin 1) :=
  (∑ t ∈ antidiagonal n, κ t.1 * κ t.2) + (n+3) • κ n

/-- The degree-`n` class in slot 6. The last summand is the section term. -/
def leafLayer (n : ℕ) : C.H 2 (Fin 1) :=
  (∑ t ∈ antidiagonal n, ψ ^ t.1 * κ t.2) + ψ ^ n

theorem centerLayer_degree (n : ℕ) : centerLayer U P n ∈ (C.H 2 (Fin 1)).degree n := by
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro t ht
    rw [← mem_antidiagonal.mp ht]
    exact SetLike.mul_mem_graded (P.kappa_degree U 2 _ s₁ _) (P.kappa_degree U 2 _ s₁ _)
  · exact nsmul_mem (P.kappa_degree U 2 _ s₁ _) _

theorem leafLayer_degree (n : ℕ) : leafLayer U P n ∈ (C.H 2 (Fin 1)).degree n := by
  have hψ (i : ℕ) : ψ ^ i ∈ (C.H 2 (Fin 1)).degree i := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded i (P.psi_degree 2 _ s₁ 0)
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro t ht
    rw [← mem_antidiagonal.mp ht]
    exact SetLike.mul_mem_graded (hψ _) (P.kappa_degree U 2 _ s₁ _)
  · exact hψ n

/-- Group the two forgotten powers by codimension after stabilization. -/
theorem center_sum (n : ℕ) :
    ∑ t ∈ antidiagonal (n+2), center U P t.1 t.2 = centerLayer U P n := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [center, single, Finset.sum_add_distrib]
  have h : (∑ t ∈ antidiagonal n, κ (t.1 + t.2)) = (n+1) • κ n := by
    calc
      _ = ∑ _t ∈ antidiagonal n, κ n :=
        Finset.sum_congr rfl fun t ht ↦ congrArg κ (mem_antidiagonal.mp ht)
      _ = _ := by rw [Finset.sum_const, Finset.Nat.card_antidiagonal]
  rw [h, centerLayer, succ_nsmul _ (n+2), succ_nsmul _ (n+1)]
  abel

/-- Group the retained and forgotten powers by codimension after stabilization. -/
theorem leaf_sum (n : ℕ) :
    ∑ t ∈ antidiagonal (n+1), leaf U P t.1 t.2 = leafLayer U P n := by
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp only [leaf, leafLayer, add_comm]

/-- Above the vertex dimension every two-flag monomial is zero.
The remaining pairs can be grouped by their total exponent. -/
private theorem poles {S : Type} [Fintype S] (s : StableArity 2 S)
    (l m : S) (w : Coefficientˣ) :
    pole P s l w * pole P s m w =
      ∑ n ∈ Finset.range (StableArity.dimension 2 S + 1), ((w : Coefficient)⁻¹ ^ n) •
        ∑ t ∈ antidiagonal n, P.psi 2 _ s l ^ t.1 * P.psi 2 _ s m ^ t.2 := by
  let d := StableArity.dimension 2 S
  let box := Finset.range (d+1) ×ˢ Finset.range (d+1)
  let f (t : ℕ × ℕ) := ((w : Coefficient)⁻¹ ^ (t.1+t.2)) •
    (P.psi 2 _ s l ^ t.1 * P.psi 2 _ s m ^ t.2)
  have hp : pole P s l w * pole P s m w = ∑ t ∈ box, f t := by
    rw [pole, pole, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_product, box, d, f,
      mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, Nat.add_comm]
  have hd : (∑ t ∈ box with t.1+t.2 ∈ Finset.range (d+1), f t) = ∑ t ∈ box, f t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht ht'
    have he : d < t.1+t.2 := Nat.lt_of_not_ge fun h ↦
      ht' (Finset.mem_filter.mpr ⟨ht, Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩)
    apply C.eq_zero_of_dimension_lt 2 _ s _ _ _ he
    apply Submodule.smul_mem
    simpa only [smul_eq_mul, mul_one] using SetLike.mul_mem_graded
      (SetLike.pow_mem_graded t.1 (P.psi_degree 2 S s l))
      (SetLike.pow_mem_graded t.2 (P.psi_degree 2 S s m))
  rw [hp, ← hd, ← Finset.sum_fiberwise_eq_sum_filter box _ (fun t ↦ t.1+t.2)]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < d+1 := Finset.mem_range.mp hn
  have layer : box.filter (fun t ↦ t.1+t.2 = n) = antidiagonal n := by
    ext t
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_antidiagonal]
    omega
  rw [layer, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  dsimp only [f]
  rw [mem_antidiagonal.mp ht]

/-- The one-flag series after forgetting the auxiliary flag. -/
theorem single_pole (w : Coefficientˣ) :
    π₁ (pole P s₂ none w) =
      ∑ n ∈ Finset.range 5, ((w : Coefficient)⁻¹ ^ (n+1)) • κ n := by
  rw [pole, show StableArity.dimension 2 (Option (Fin 1)) = 5 by decide,
    map_sum, Finset.sum_range_succ']
  simp only [map_smul, push_single, single, smul_zero, add_zero]

include H in
/-- The full slot-5 flag product, through codimension four on the one-point space. -/
theorem center_pole (w : Coefficientˣ) :
    π₁ (π₂ (pole P s₃ (some none) w * pole P s₃ none w)) =
      ∑ n ∈ Finset.range 5, ((w : Coefficient)⁻¹ ^ (n+2)) • centerLayer U P n := by
  rw [poles, show StableArity.dimension 2 (Option (Option (Fin 1))) = 6 by decide,
    map_sum, map_sum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [map_smul, map_sum, push_center U P H, center_sum]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, center, single, add_zero, smul_zero]

include H in
/-- The full slot-6 flag product, through codimension four on the one-point space. -/
theorem leaf_pole (w : Coefficientˣ) :
    π₁ (pole P s₂ (some 0) w * pole P s₂ none w) =
      ∑ n ∈ Finset.range 5, ((w : Coefficient)⁻¹ ^ (n+1)) • leafLayer U P n := by
  rw [poles, show StableArity.dimension 2 (Option (Fin 1)) = 5 by decide,
    map_sum, Finset.sum_range_succ']
  simp only [map_smul, map_sum, push_leaf U P H, leaf_sum]
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, leaf, smul_zero, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoMarkedKappa

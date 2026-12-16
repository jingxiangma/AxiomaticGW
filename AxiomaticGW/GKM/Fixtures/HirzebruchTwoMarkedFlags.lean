/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFlags
public import AxiomaticGW.GKM.GenusTwoLocalizationClass
public import AxiomaticGW.Tautological.StrataRealizationDegree
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Smoothing flags on the genus-two vertex of the exceptional double

The moving coefficient already includes the constant denominator of
each flag. We retain its full normalized series. One or two forgetful
pushforwards contribute to the fundamental coefficient, including the
collision of two auxiliary flags.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedFlags

open EquivariantCoefficients PsiBoundaryExpansion GiventalRationalTailRestriction
open HirzebruchTwoWindow (TwoFlagLaws)
open GenusTwoLocalizationClass (stable)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (D : ConnectedDegreeZero C) (H : TwoFlagLaws U P)

local notation "s₁" => stable 1
local notation "s₂" => StableArity.option (stable 1)
local notation "s₃" => StableArity.option (StableArity.option (stable 1))
local notation "π₁" => U.push 2 _ s₁
local notation "π₂" => U.push 2 _ s₂
local notation "o" => P.psi 2 _ s₂ (some 0)
local notation "y" => P.psi 2 _ s₂ none
local notation "a" => P.psi 2 _ s₃ (some none)
local notation "b" => P.psi 2 _ s₃ none
local notation "sc" => D.scalar 2 (Fin 1) s₁

/-- The inverse smoothing factor divided by its constant term. -/
def pole {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S) (i : S)
    (w : Coefficientˣ) : C.H g S :=
  ∑ k ∈ Finset.range (StableArity.dimension g S + 1),
    ((w : Coefficient)⁻¹ ^ k) • (P.psi g S s i ^ k)

/-- Recover the unnormalized inverse Euler factor. -/
theorem pole_eq {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S) (i : S)
    (w : Coefficientˣ) :
    pole P s i w = (w : Coefficient) • StableBridgeLocalization.flag P s i w := by
  rw [pole, StableBridgeLocalization.flag, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, Units.val_inv_eq_inv_val, pow_succ', mul_inv_cancel_left₀ w.ne_zero]

theorem scalar_pole (w : Coefficientˣ) : sc (pole P s₁ 0 w) = 1 := by
  rw [pole, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero, pow_zero, one_smul, map_one]
  · intro k _ hk
    have hd : P.psi 2 _ s₁ 0 ^ k ∈ (C.H 2 (Fin 1)).degree k := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (P.psi_degree 2 _ s₁ 0)
    exact D.scalar_eq_zero_of_mem_degree s₁ hk (Submodule.smul_mem _ _ hd)

include H in
/-- The section through the original marking contracts to the fundamental class. -/
theorem section_one : π₁ (tailPush H.sep s₁ 0 1) = 1 := by
  let e := (finSuccEquiv' (0 : Fin 1)).symm
  let z := C.rename 2 _ _ (stable 0).option.option (stable 0).option.option
    (swapDoubleOption (Fin 0)) (tailPush H.sep (stable 0).option none 1)
  have hs : C.rename 2 _ _ (stable 0).option.option s₂ e.optionCongr z =
      tailPush H.sep s₁ 0 1 := by
    dsimp only [z]
    rw [tailPush_divisor, rename_divisor, rename_divisor, tailPush_divisor,
      ← divisor_reindex H.sep (tailMainStable s₁ 0) tailStable tailStable
        (Equiv.swap false true) (tailLabels 0)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  have hu := congrArg (fun f ↦ f z) (U.push_rename 2 _ _ (stable 0).option s₁ e)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hs] at hu
  have hz : U.push 2 _ (stable 0).option z = 1 := H.Q.contract_tail 2 _ (stable 0) 1
  rw [hu, hz, map_one]

include H in
/-- The section through the first auxiliary flag contracts to the fundamental class. -/
theorem section_two : π₂ (tailPush H.sep s₂ none 1) = 1 := by
  have swap : C.rename 2 _ _ s₃ s₃ (swapDoubleOption (Fin 1))
      (tailPush H.sep s₂ none 1) = tailPush H.sep s₂ none 1 := by
    rw [tailPush_divisor, rename_divisor,
      ← divisor_reindex H.sep (tailMainStable s₂ none) tailStable tailStable
        (Equiv.swap false true) (tailLabels none)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  have h := H.Q.contract_tail 2 _ s₁ 1
  rw [swap] at h
  exact h

include H in
/-- Forgetting an undecorated flag lowers a positive retained cotangent power by one. -/
theorem push_old {S : Type} [Fintype S] [DecidableEq S] (s : StableArity 2 S)
    (i : S) (sec : U.push 2 _ s (tailPush H.sep s i 1) = 1) (k : ℕ) :
    U.push 2 _ s (P.psi 2 _ s.option (some i) ^ (k+1)) = P.psi 2 _ s i ^ k := by
  have hc := forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s i k
  have hz := U.push_eq_zero_of_degree_zero 2 _ s 1 SetLike.GradedOne.one_mem
  have ht := forget_mul_tailPush H.sep H.T s i (P.psi 2 _ s i ^ k) 1
  rw [mul_one] at ht
  rw [sub_eq_iff_eq_add.mp hc.symm, map_add, ← ht, U.projection_formula, sec, mul_one,
    ← mul_one (C.forget 2 _ s _), U.projection_formula, hz, mul_zero, zero_add]

variable (hk : P.kappa U 2 _ s₁ 0 = 3)

include hk in
private theorem new_one : π₁ y = 3 := by
  simpa only [PsiClasses.kappa, Nat.zero_add, pow_one] using hk

private theorem powers {S : Type} [Fintype S] (s : StableArity 2 S) (i : S) (m : ℕ) :
    P.psi 2 S s i ^ m ∈ (C.H 2 S).degree m := by
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded m (P.psi_degree 2 S s i)

include hk in
private theorem new_scalar (m : ℕ) :
    sc (π₁ (y ^ m)) = if m = 1 then 3 else 0 := by
  match m with
  | 0 => rw [pow_zero, U.push_eq_zero_of_degree_zero _ _ _ _ SetLike.GradedOne.one_mem,
      map_zero, if_neg (by decide)]
  | 1 => rw [pow_one, new_one U P hk, map_ofNat, if_pos rfl]
  | m+2 =>
    rw [if_neg (by omega)]
    exact D.scalar_eq_zero_of_mem_degree s₁ (Nat.succ_ne_zero m)
      (U.push_degree _ _ _ (m+1) _ (powers P s₂ none (m+2)))

include H hk in
private theorem leaf_term (i j : ℕ) :
    sc (π₁ (o ^ i * y ^ j)) = if i = 0 then (if j = 1 then 3 else 0)
      else if i = 1 ∧ j = 0 then 1 else 0 := by
  match i, j with
  | 0, j => rw [pow_zero, one_mul, new_scalar U P D hk, if_pos rfl]
  | i+1, 0 =>
    rw [pow_zero, mul_one, push_old U P H s₁ 0 (section_one U P H)]
    cases i with
    | zero => rw [pow_zero, map_one, if_neg (by decide), if_pos (by decide)]
    | succ i =>
      rw [if_neg (by omega), if_neg (by omega)]
      exact D.scalar_eq_zero_of_mem_degree s₁ (Nat.succ_ne_zero i) (powers P s₁ 0 (i+1))
  | i+1, j+1 =>
    rw [if_neg (by omega), if_neg (by omega)]
    have hg := SetLike.mul_mem_graded (powers P s₂ (some 0) (i+1)) (powers P s₂ none (j+1))
    exact D.scalar_eq_zero_of_mem_degree s₁ (show i+1+j ≠ 0 by omega)
      (U.push_degree _ _ _ (i+1+j) _ hg)

include H hk in
private theorem center_term (i j : ℕ) :
    sc (π₁ (π₂ (a ^ i * b ^ j))) = if i+j = 2 then (if i = 1 then 12 else 3) else 0 := by
  have low {d : ℕ} (x : C.H 2 (Option (Option (Fin 1))))
      (hx : x ∈ (C.H 2 (Option (Option (Fin 1)))).degree d) (hd : d ≠ 2) :
      sc (π₁ (π₂ x)) = 0 := by
    match d with
    | 0 => rw [U.push_eq_zero_of_degree_zero _ _ _ _ hx, map_zero, map_zero]
    | 1 => rw [U.push_eq_zero_of_degree_zero _ _ _ _ (U.push_degree _ _ _ 0 _ hx), map_zero]
    | n+2 =>
      exact D.scalar_eq_zero_of_mem_degree s₁ (show n ≠ 0 by omega)
        (U.push_degree _ _ _ n _ (U.push_degree _ _ _ (n+1) _ hx))
  split
  · rename_i he
    rcases (show (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pow_zero, mul_one, push_old U P H s₂ none (section_two U P H) 1, pow_one,
        new_one U P hk, map_ofNat, if_neg (by decide)]
    · have alt := forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ none 0
      simp only [Nat.zero_add, pow_one, pow_zero] at alt
      have hk₂ : π₂ b = 4 := by
        have h := H.Q.forget_kappa H.irr P H.K H.hK H.T 2 _ s₁ 0
        rw [hk, map_ofNat, pow_zero] at h
        have h' := sub_eq_iff_eq_add.mp h.symm
        simpa only [PsiClasses.kappa, Nat.zero_add, pow_one, show (3 : C.H 2 (Option (Fin 1))) +
          1 = 4 by norm_num] using h'
      rw [pow_one, pow_one, sub_eq_iff_eq_add.mp alt.symm, add_mul, mul_comm (tailPush _ _ _ _),
        newPsi_mul_tailPush, add_zero, U.projection_formula, hk₂,
        show y * 4 = (4 : ℕ) • y by simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_comm],
        map_nsmul, new_one U P hk, map_nsmul, map_ofNat, if_pos rfl]
      norm_num
    · have h := H.Q.forget_kappa H.irr P H.K H.hK H.T 2 _ s₁ 1
      have h' := sub_eq_iff_eq_add.mp h.symm
      rw [pow_one] at h'
      change π₂ (b ^ 2) = _ at h'
      rw [pow_zero, one_mul, h', map_add, new_one U P hk, ← mul_one (C.forget _ _ _ _),
        U.projection_formula, U.push_eq_zero_of_degree_zero _ _ _ _ SetLike.GradedOne.one_mem,
        mul_zero, zero_add, map_ofNat, if_neg (by decide)]
  · exact low _ (SetLike.mul_mem_graded (powers P s₃ (some none) i) (powers P s₃ none j)) ‹_›

include hk in
/-- A single forgotten flag contributes the dilaton coefficient. -/
theorem scalar_one (w : Coefficientˣ) :
    sc (π₁ (pole P s₂ none w)) = 3 / (w : Coefficient) := by
  rw [pole, map_sum, map_sum, Finset.sum_eq_single_of_mem 1
    (show 1 ∈ Finset.range (StableArity.dimension 2 (Option (Fin 1)) + 1) by decide)]
  · rw [map_smul, map_smul, new_scalar U P D hk, if_pos rfl, pow_one, smul_eq_mul,
      mul_comm, div_eq_mul_inv]
  · intro k _ hk'
    rw [map_smul, map_smul, new_scalar U P D hk, if_neg hk', smul_zero]

include H hk in
/-- When the first flag carries the retained marking, the two linear
terms contribute one from the section and three from the dilaton. -/
theorem scalar_leaf (w : Coefficientˣ) :
    sc (π₁ (pole P s₂ (some 0) w * pole P s₂ none w)) = 4 / (w : Coefficient) := by
  rw [pole, pole, show StableArity.dimension 2 (Option (Fin 1)) = 5 by decide]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, leaf_term U P D H hk]
  simp +decide only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    smul_eq_mul, mul_zero, add_zero, zero_add, ↓reduceIte]
  ring

include H hk in
/-- When both flags are forgotten, the quadratic profiles contribute
3, 12 and 3. Counting the two dilaton factors alone would miss both
section terms. -/
theorem scalar_center (w : Coefficientˣ) :
    sc (π₁ (π₂ (pole P s₃ (some none) w * pole P s₃ none w))) =
      18 / (w : Coefficient)^2 := by
  rw [pole, pole, show StableArity.dimension 2 (Option (Option (Fin 1))) = 6 by decide]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, center_term U P D H hk]
  simp +decide only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    smul_eq_mul, mul_zero, add_zero, zero_add, ↓reduceIte]
  ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedFlags

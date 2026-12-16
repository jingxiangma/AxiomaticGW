/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicFlag
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicForget
public import AxiomaticGW.GKM.UnstableTailLocalization

/-! # Stabilizing the two rational tips of a primitive genus-two cover
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicStabilization

open GenusTwoLocalizationClass (stable)
open StableBridgeLocalization (flag)
open UnstableTailLocalization (unmarked)
open PrimitiveCubicForget (translation)

variable {R : Type*} [Field R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (P : PsiClasses C) (U : ForgetfulPushforward C I)
    (x : C.H 2 (Fin 1)) (z : C.H 2 (Option (Fin 1))) (u : Rˣ)

local notation "s₁" => stable 1
local notation "p" => P.psi 2 (Fin 1) (stable 1) 0
local notation "q" => P.psi 2 (Option (Fin 1)) (StableArity.option (stable 1)) none

/-- At a marked rational end, the attaching flag becomes the surviving marking.
Transporting its label gives the original unstable-tail operation at power zero. -/
theorem relabel (a : R) :
    let h : StableArity 2 (Option (Fin 0)) := (stable 0).option
    let e : Fin 1 ≃ Option (Fin 0) := finSuccEquiv 0
    C.rename 2 _ _ s₁ h e (a • (x * flag P s₁ 0 u)) =
      UnstableTailLocalization.marked P h u (C.rename 2 _ _ s₁ h e x) a 0 := by
  dsimp only
  simp only [UnstableTailLocalization.marked, pow_zero, mul_one, map_smul, map_mul,
    flag, map_sum, map_pow, P.rename_psi, finSuccEquiv_zero]
  rfl

omit [Algebra ℚ R] in
private theorem cancel (n : ℕ) :
    (u : R) * (↑u⁻¹ : R) ^ (n + 1) = ((u : R) ^ n)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, pow_succ', mul_inv_cancel_left₀ u.ne_zero, inv_pow]

/-- The distal mark contributes the constant displacement and the three
inverse-leg terms. Its last power has pure codimension four. -/
theorem carried :
    (u : R) • (x * flag P s₁ 0 u) -
      (x + ∑ m : Fin 3, ((u : R) ^ (m.val + 1))⁻¹ • (p ^ (m.val + 1) * x)) ∈
        (C.H 2 (Fin 1)).degree 4 := by
  have hd : StableArity.dimension 2 (Fin 1) = 4 := by decide
  rw [mul_comm x, flag, hd, Finset.sum_mul, Finset.smul_sum]
  simp only [smul_mul_assoc, smul_smul, cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hs := PrimitiveCubicFlag.top P s₁ 0 4 hd x
  simp only [Fin.sum_univ_three, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, inv_one, one_smul, one_mul,
    Nat.reduceAdd]
  convert (Submodule.smul_mem _ ((u : R) ^ 4)⁻¹ hs) using 1
  abel

/-- At the unmarked rational end, forgetting the flag drops the constant
power. Its first power gives the genus-two dilaton factor, the next three
are translations, and the fifth power pushes into codimension four. -/
theorem forgotten (hp : z = C.forget 2 _ s₁ x) (hk : P.kappa U 2 _ s₁ 0 = 3) :
    (u : R) • unmarked P U s₁ u z +
      ((3 : R) • x + ∑ m : Fin 3, ((u : R) ^ (m.val + 1))⁻¹ • translation P U z m) ∈
        (C.H 2 (Fin 1)).degree 4 := by
  have hd : StableArity.dimension 2 (Option (Fin 1)) = 5 := by decide
  have h0 : U.push 2 _ s₁ z = 0 := by
    rw [hp, ← mul_one (C.forget 2 _ s₁ _), U.projection_formula,
      U.push_eq_zero_of_degree_zero 2 _ s₁ _ SetLike.GradedOne.one_mem, mul_zero]
  have h1 : U.push 2 _ s₁ (q * z) = (3 : R) • x := by
    rw [hp, mul_comm, U.projection_formula]
    rw [PsiClasses.kappa, zero_add, pow_one] at hk
    rw [hk, Algebra.smul_def, map_ofNat, mul_comm]
  have ht : U.push 2 _ s₁ (q ^ 5 * z) ∈ (C.H 2 (Fin 1)).degree 4 :=
    U.push_degree 2 _ s₁ 4 _ (PrimitiveCubicFlag.top P (stable 1).option none 5 hd z)
  have hc (n : ℕ) : (u : R) * (-(u : R) * (↑u⁻¹ : R) ^ (n + 2)) =
      -((u : R) ^ n)⁻¹ := by
    rw [neg_mul, mul_neg, cancel u (n+1), ← inv_pow, pow_succ', mul_inv_cancel_left₀ u.ne_zero,
      inv_pow]
  rw [unmarked, mul_comm z, flag, hd, Finset.sum_mul, map_sum, Finset.sum_range_succ']
  simp only [smul_mul_assoc, map_smul, pow_zero, one_mul, h0, smul_zero, add_zero,
    Finset.smul_sum, smul_smul, hc]
  simp only [Fin.sum_univ_three, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Fin.val_zero, Fin.val_one, Fin.val_two, translation, Nat.reduceAdd, pow_one, h1,
    pow_zero, inv_one, neg_smul, one_smul]
  convert (Submodule.neg_mem _ (Submodule.smul_mem _ ((u : R) ^ 4)⁻¹ ht)) using 1
  abel

end AxiomaticGW.GKM.PrimitiveCubicStabilization

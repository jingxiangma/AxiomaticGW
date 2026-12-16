/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFlags
import Mathlib.Tactic.Ring

/-! # Higher cotangent powers at the twice-flagged elliptic center

With two powers on the original mark only the constant and linear smoothing
terms survive. With three powers only the constant term survives. We forget
the two flags before applying the Hodge factor on the one-marked curve.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow
open EquivariantCoefficients EllipticCoverStabilization PsiBoundaryExpansion
open GenusOnePsi (stableArity)
open StableBridgeLocalization (flag psi_pow_zero)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C) (H : TwoFlagLaws U P)

local notation "s₁" => stableArity
local notation "s₂" => stableArity.option
local notation "s₃" => stableArity.option.option
local notation "ψ" => P.psi 1 _ s₁ 0
local notation "x₀" => P.psi 1 _ s₂ (some 0)
local notation "y" => P.psi 1 _ s₂ none
local notation "z" => P.psi 1 _ s₃ (some (some 0))
local notation "a" => P.psi 1 _ s₃ (some none)
local notation "b" => P.psi 1 _ s₃ none
local notation "π₁" => U.push 1 _ s₁
local notation "π₂" => U.push 1 _ s₂

/-- The exponent is the actual cotangent power at the old mark before stabilization. -/
def higherCenter (h : Coefficient) (w : Coefficientˣ) (m : ℕ) : C.H 1 (Fin 1) :=
  π₁ (π₂ (C.forget 1 _ s₂ (C.forget 1 _ s₁ (1 - h • ψ)) *
    (z ^ m * (flag P s₃ (some none) w * flag P s₃ none w))))

include H in
private theorem push_mark_power (k : ℕ) : π₂ (z ^ (k + 1)) = x₀ ^ k := by
  let e := Equiv.swap (none : Option (Fin 1)) (some 0)
  have hx := congrArg (fun f ↦ f (a ^ (k + 1))) (U.push_rename 1 _ _ s₂ s₂ e)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_pow,
    P.rename_psi, push_old U P H] at hx
  exact hx

private theorem old_square_push (L : Laws U P) : π₁ (x₀ ^ 2) = ψ := by
  rw [L.old_square, U.projection_formula, L.old, mul_one]

include H in
private theorem square_old_flag (L : Laws U P) :
    π₁ (π₂ (z ^ 2 * a)) = ψ + ψ := by
  have hc := forget_psi_eq H.sep H.irr P H.K H.hK s₂ none
  rw [sub_eq_iff_eq_add.mp hc.symm, mul_add, map_add, mul_comm (z ^ 2),
    U.projection_formula, push_mark_power U P H 1, pow_one,
    psi_ne_pow_mul_tailPush H.sep P s₂ none (some 0) (by decide), mul_one,
    push_section U P H, map_add, old_square_push U P L, mul_comm (y), L.mixed,
    U.projection_formula, L.new, mul_one]

include H in
private theorem square_new_flag (L : Laws U P) :
    π₁ (π₂ (z ^ 2 * b)) = ψ + ψ := by
  have hc := forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ (some 0) 1
  have hk := H.Q.forget_kappa H.irr P H.K H.hK H.T 1 _ s₁ 0
  simp only [PsiClasses.kappa, pow_zero, zero_add, pow_one, L.new, map_one] at hk
  rw [sub_eq_iff_eq_add.mp hc.symm, add_mul, mul_comm (tailPush _ _ _ _),
    newPsi_mul_tailPush, add_zero, U.projection_formula, sub_eq_iff_eq_add.mp hk.symm,
    mul_add, mul_one, map_add, old_square_push U P L]

private theorem excess (m i j : ℕ) (ho : 3 < m + i + j) :
    z ^ m * (a ^ i * b ^ j) = 0 := by
  have power (k : ℕ) (l : Option (Option (Fin 1))) :
      (P.psi 1 _ s₃ l) ^ k ∈ (C.H 1 (Option (Option (Fin 1)))).degree k := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (P.psi_degree 1 _ s₃ l)
  apply C.eq_zero_of_dimension_lt 1 _ s₃ _ _
    (SetLike.mul_mem_graded (power m _) (SetLike.mul_mem_graded (power i _) (power j _)))
  rw [show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide]
  omega

private theorem short_flags (w : Coefficientˣ) (m : ℕ) (hm : 2 ≤ m) :
    z ^ m * (flag P s₃ (some none) w * flag P s₃ none w) =
      ((w : Coefficient)⁻¹)^2 • z ^ m +
      ((w : Coefficient)⁻¹)^3 • (z ^ m * a + z ^ m * b) := by
  rw [flag, flag, show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val]
  simp (disch := omega) only [excess P]
  simp only [pow_zero, pow_one, one_mul, mul_one, Algebra.smul_def, map_pow]
  ring

/-- The two linear smoothing terms each contribute twice the cotangent. -/
theorem secondCenter_eq (L : Laws U P) (H : TwoFlagLaws U P)
    (h : Coefficient) (w : Coefficientˣ) :
    higherCenter U P h w 2 = normal P (((w : Coefficient)⁻¹)^2)
      (4 * ((w : Coefficient)⁻¹)^3 - h * ((w : Coefficient)⁻¹)^2) := by
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [higherCenter, U.projection_formula, U.projection_formula, short_flags P w 2 le_rfl]
  simp only [map_smul, map_add, push_mark_power U P H 1, pow_one, L.old,
    square_old_flag U P H L, square_new_flag U P H L]
  have four : (ψ + ψ) + (ψ + ψ) = (4 : Coefficient) • ψ := by
    rw [Algebra.smul_def, map_ofNat]
    ring
  rw [four, smul_smul, normal, sub_mul, one_mul, mul_add,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    mul_one, hψ, smul_zero, smul_zero, add_zero, smul_smul, sub_smul, add_sub_assoc,
    mul_comm _ (4 : Coefficient)]

/-- At the dimension cutoff the two constant poles multiply the sole surviving term. -/
theorem thirdCenter_eq (L : Laws U P) (H : TwoFlagLaws U P)
    (h : Coefficient) (w : Coefficientˣ) :
    higherCenter U P h w 3 = normal P 0 (((w : Coefficient)⁻¹)^2) := by
  have ha : z ^ 3 * a = 0 := by
    simpa only [pow_one, pow_zero, mul_one] using excess P 3 1 0 (by decide)
  have hb : z ^ 3 * b = 0 := by
    simpa only [pow_one, pow_zero, one_mul] using excess P 3 0 1 (by decide)
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [higherCenter, U.projection_formula, U.projection_formula, short_flags P w 3 (by decide),
    ha, hb, zero_add, smul_zero, add_zero, map_smul, map_smul, push_mark_power U P H 2,
    old_square_push U P L, normal, zero_smul, zero_add, sub_mul, one_mul, smul_mul_assoc,
    mul_smul_comm, hψ, smul_zero, smul_zero, sub_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow

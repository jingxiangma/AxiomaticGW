/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFlags
import Mathlib.Tactic.Ring

/-! # The first descendant at the twice-flagged elliptic center

The original cotangent is evaluated before forgetting either flag. If the
new flag has exponent zero, its section with the old flag contributes a
second summand. A positive new power annihilates both section corrections.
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

/-- The elliptic center with a single old cotangent and two equal smoothing weights. -/
def firstCenter (h : Coefficient) (w : Coefficientˣ) : C.H 1 (Fin 1) :=
  π₁ (π₂ (C.forget 1 _ s₂ (C.forget 1 _ s₁ (1 - h • ψ)) *
    (z * (flag P s₃ (some none) w * flag P s₃ none w))))

include H in
private theorem push_mark : π₂ z = 1 := by
  let e := Equiv.swap (none : Option (Fin 1)) (some 0)
  have hx := congrArg (fun f ↦ f a) (U.push_rename 1 _ _ s₂ s₂ e)
  have hy := push_old U P H 0
  rw [pow_one, pow_zero] at hy
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, P.rename_psi, hy, map_one] at hx
  exact hx

include H in
private theorem first_old (i : ℕ) :
    π₂ (z * a ^ (i + 1)) = y ^ (i + 1) + x₀ * y ^ i := by
  have hc := forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ none i
  rw [sub_eq_iff_eq_add.mp hc.symm, mul_add, map_add, mul_comm (z),
    U.projection_formula, push_mark U P H, mul_one,
    psi_ne_mul_tailPush H.sep P s₂ none (some 0) (by decide), push_section U P H]

include H in
private theorem first_new (i j : ℕ) :
    π₁ (π₂ (z * (a ^ i * b ^ (j + 1)))) =
      π₁ (y ^ (j + 1)) * π₁ (x₀ * y ^ i) + π₁ (x₀ * y ^ (j + i)) := by
  have mixed : a ^ i * b ^ (j + 1) = C.forget 1 _ s₂ (y ^ i) * b ^ (j + 1) := by
    cases i with
    | zero => rw [pow_zero, pow_zero, map_one]
    | succ i =>
      rw [forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ none i, sub_mul,
        mul_comm (tailPush _ _ _ _), pow_succ (b) j, mul_assoc _ (b) (tailPush _ _ _ _),
        newPsi_mul_tailPush, mul_zero, sub_zero]
  have mark : z * b ^ (j + 1) = C.forget 1 _ s₂ x₀ * b ^ (j + 1) := by
    rw [forget_psi_eq H.sep H.irr P H.K H.hK s₂ (some 0), sub_mul,
      mul_comm (tailPush _ _ _ _), pow_succ (b) j, mul_assoc _ (b) (tailPush _ _ _ _),
      newPsi_mul_tailPush, mul_zero, sub_zero]
  have hk := H.Q.forget_kappa H.irr P H.K H.hK H.T 1 _ s₁ j
  rw [mixed, mul_left_comm, mark, ← mul_assoc, ← map_mul, U.projection_formula,
    mul_comm (y ^ i), mul_comm (x₀ * y ^ i)]
  change π₁ (P.kappa U 1 _ s₂ j * (x₀ * y ^ i)) = _
  rw [sub_eq_iff_eq_add.mp hk.symm, add_mul, map_add, U.projection_formula,
    mul_left_comm (y ^ j), ← pow_add]
  rfl

private theorem first_power (L : Laws U P) (i : ℕ) :
    π₁ (x₀ * y ^ i) = match i with
      | 0 => 1
      | 1 => ψ
      | _ => 0 := by
  match i with
  | 0 =>
    rw [pow_zero, mul_one]
    exact L.old
  | 1 =>
    rw [pow_one, L.mixed, U.projection_formula, L.new, mul_one]
    rfl
  | k + 2 =>
    have hz : x₀ * y ^ (k + 2) = 0 := by
      have hy : y ^ (k + 2) ∈ (C.H 1 (Option (Fin 1))).degree (k + 2) := by
        simpa only [smul_eq_mul, mul_one] using
          SetLike.pow_mem_graded (k + 2) (P.psi_degree 1 _ s₂ none)
      exact C.eq_zero_of_dimension_lt 1 _ s₂ _ _
        (SetLike.mul_mem_graded (P.psi_degree 1 _ s₂ (some 0)) hy)
        (by rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]; omega)
    rw [hz, map_zero]
    rfl

include H in
private theorem first_flags (L : Laws U P) (w : Coefficientˣ) :
    π₁ (π₂ (z * (flag P s₃ (some none) w * flag P s₃ none w))) =
      normal P (4 * ((w : Coefficient)⁻¹)^3) (6 * ((w : Coefficient)⁻¹)^4) := by
  have hz : π₁ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s₁ _ SetLike.GradedOne.one_mem
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [flag, flag, show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val]
  simp only [first_new U P H]
  simp only [pow_zero, mul_one, first_old U P H, push_mark U P H, map_add, hz, L.old,
    first_power U P L, push_power U P L, zero_mul, one_mul, mul_zero, hψ, smul_zero,
    zero_add, add_zero]
  simp only [normal, Algebra.smul_def, map_mul, map_pow, map_ofNat]
  ring

/-- The two total-flag-degree-one profiles contribute two units each.
The three degree-two profiles each contribute twice the cotangent. -/
theorem firstCenter_eq (L : Laws U P) (H : TwoFlagLaws U P)
    (h : Coefficient) (w : Coefficientˣ) :
    firstCenter U P h w = normal P (4 * ((w : Coefficient)⁻¹)^3)
      (6 * ((w : Coefficient)⁻¹)^4 - 4 * h * ((w : Coefficient)⁻¹)^3) := by
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [firstCenter, U.projection_formula, U.projection_formula, first_flags U P H L,
    normal, normal, sub_mul, one_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_one, hψ, smul_zero, smul_zero, add_zero, smul_smul,
    sub_smul, add_sub_assoc]
  congr 3
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow

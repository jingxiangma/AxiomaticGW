/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairVolumes
import AxiomaticGW.GKM.GiventalRationalTailRestriction
import Mathlib.Tactic.Ring

/-! # Two equal smoothing weights on a contracted elliptic component

If the mark is on a rational leaf, its flag is retained on the elliptic curve.
If the mark lies on the center, both flags are forgotten. The two-flag
pushforward uses the section correction for an old power and the kappa
pullback for a positive new power. Moving edge factors and leaf symmetries
are external to the elliptic vertex.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow
open EquivariantCoefficients EllipticCoverStabilization PsiBoundaryExpansion
open GenusOnePsi (stableArity)
open StableBridgeLocalization (flag psi_pow_zero)
open GiventalRationalTailRestriction

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

local notation "s₁" => stableArity
local notation "s₂" => stableArity.option
local notation "s₃" => stableArity.option.option
local notation "ψ" => P.psi 1 _ s₁ 0
local notation "y" => P.psi 1 _ s₂ none
local notation "a" => P.psi 1 _ s₃ (some none)
local notation "b" => P.psi 1 _ s₃ none
local notation "π₁" => U.push 1 _ s₁
local notation "π₂" => U.push 1 _ s₂

/-- The marking on the leaf replaces the old flag. Only the other flag is forgotten. -/
def markedLeaf (h : Coefficient) (w : Coefficientˣ) : C.H 1 (Fin 1) :=
  π₁ (C.forget 1 _ s₁ (1 - h • ψ) * (flag P s₂ (some 0) w * flag P s₂ none w))

/-- Both flags are auxiliary when the original mark lies on the elliptic center. -/
def markedCenter (h : Coefficient) (w : Coefficientˣ) : C.H 1 (Fin 1) :=
  π₁ (π₂ (C.forget 1 _ s₂ (C.forget 1 _ s₁ (1 - h • ψ)) *
    (flag P s₃ (some none) w * flag P s₃ none w)))

/-- Expand the surviving flag and use the one-flag pushforward at each old power. -/
theorem markedLeaf_eq (L : Laws U P) (h : Coefficient) (w : Coefficientˣ) :
    markedLeaf U P h w = normal P (2 * ((w : Coefficient)⁻¹)^3)
      (3 * ((w : Coefficient)⁻¹)^4 - 2 * h * ((w : Coefficient)⁻¹)^3) := by
  rw [markedLeaf, flag, Finset.sum_mul, Finset.mul_sum, map_sum]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, ← unmarked_flag,
    unmarked_eq U P L, normal_smul, Units.val_inv_eq_inv_val]
  rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, normal_add,
    constant, linear]
  apply congrArg₂ (normal P) <;> ring

/-- Geometric operations for the resolved square of the two forgetting maps. -/
structure TwoFlagLaws where
  /-- Proper separating pushforward for the three-point section. -/
  sep : SeparatingPushforward C I
  /-- Proper nonseparating pushforward in the boundary realization. -/
  irr : NonseparatingPushforward C I
  /-- Cotangent pullback with the section correction. -/
  K : PsiForgetFormula P
  /-- The correction is the realized three-point tail. -/
  hK : TailCompatible K sep irr
  /-- Restricting a pulled-back class to the section recovers the original. -/
  T : TailForgetCompatible C
  /-- Base change and contraction in the resolved universal-curve square. -/
  Q : ForgetfulSquareCompatibility U sep

/-- The elliptic pair geometry supplies all the required operations. -/
def TwoFlagLaws.ofGeometry {U : ForgetfulPushforward C I} {P : PsiClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (G : EllipticPairVolumes.Geometry U F N P) : TwoFlagLaws U P :=
  ⟨F, N, G.K, G.hK, G.T, G.Q⟩

variable (H : TwoFlagLaws U P)

include H in
/-- Contract the section where the two flag markings meet, with any main insertion. -/
theorem push_section (z : C.H 1 (Option (Fin 1))) :
    π₂ (tailPush H.sep s₂ none z) = z := by
  have swap : C.rename 1 _ _ s₃ s₃ (swapDoubleOption (Fin 1))
      (tailPush H.sep s₂ none 1) = tailPush H.sep s₂ none 1 := by
    rw [tailPush_divisor, rename_divisor,
      ← divisor_reindex H.sep (tailMainStable s₂ none) tailStable tailStable
        (Equiv.swap false true) (tailLabels none)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  have id := H.Q.contract_tail 1 _ s₁ 1
  rw [swap] at id
  have ht := forget_mul_tailPush H.sep H.T s₂ none z 1
  rw [mul_one] at ht
  rw [← ht, U.projection_formula, id, mul_one]

include H in
/-- Forgetting the other flag lowers a positive power of the old flag by one. -/
theorem push_old (i : ℕ) : π₂ (a ^ (i + 1)) = y ^ i := by
  have hc := forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ none i
  have hz : π₂ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s₂ _ SetLike.GradedOne.one_mem
  rw [sub_eq_iff_eq_add.mp hc.symm, map_add, push_section,
    ← mul_one (C.forget 1 _ s₂ _), U.projection_formula, hz, mul_zero, zero_add]

-- A positive new power annihilates the section. The pulled-back old power
-- then multiplies the new kappa class, including its one-marking correction.
include H in
private theorem push_new (i j : ℕ) :
    π₁ (π₂ (a ^ i * b ^ (j + 1))) =
      π₁ (y ^ (j + 1)) * π₁ (y ^ i) + π₁ (y ^ (j + i)) := by
  have mixed : a ^ i * b ^ (j + 1) = C.forget 1 _ s₂ (y ^ i) * b ^ (j + 1) := by
    cases i with
    | zero => rw [pow_zero, pow_zero, map_one]
    | succ i =>
      rw [forget_psi_pow_succ H.sep H.irr P H.K H.hK H.T s₂ none i, sub_mul,
        mul_comm (tailPush _ _ _ _), pow_succ (b) j, mul_assoc _ (b) (tailPush _ _ _ _),
        newPsi_mul_tailPush, mul_zero, sub_zero]
  have hk := H.Q.forget_kappa H.irr P H.K H.hK H.T 1 _ s₁ j
  rw [mixed, U.projection_formula, mul_comm (y ^ i)]
  change π₁ (P.kappa U 1 _ s₂ j * y ^ i) = _
  rw [sub_eq_iff_eq_add.mp hk.symm, add_mul, map_add, U.projection_formula, ← pow_add]
  rfl

/-- Forget the last flag, leaving only the original elliptic marking. -/
theorem push_power (L : Laws U P) (k : ℕ) :
    π₁ (y ^ k) = match k with
      | 1 => 1
      | 2 => ψ
      | _ => 0 := by
  match k with
  | 0 =>
    rw [pow_zero]
    exact U.push_eq_zero_of_degree_zero 1 _ s₁ _ SetLike.GradedOne.one_mem
  | 1 =>
    rw [pow_one]
    exact L.new
  | 2 => exact L.kappa
  | k + 3 =>
    rw [psi_pow_zero P s₂ none _ (by
      rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
      omega), map_zero]
    rfl

include H in
private theorem flags_eq (L : Laws U P) (w : Coefficientˣ) :
    π₁ (π₂ (flag P s₃ (some none) w * flag P s₃ none w)) =
      normal P (4 * ((w : Coefficient)⁻¹)^4) (6 * ((w : Coefficient)⁻¹)^5) := by
  have hz : π₂ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s₂ _ SetLike.GradedOne.one_mem
  have hz₁ : π₁ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s₁ _ SetLike.GradedOne.one_mem
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [flag, flag, show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val]
  simp only [push_new U P H]
  simp only [pow_zero, mul_one, push_old U P H, hz, hz₁, map_zero,
    push_power U P L, zero_mul, one_mul, mul_zero, hψ, smul_zero, zero_add, add_zero]
  simp only [normal, Algebra.smul_def, map_mul, map_pow, map_ofNat]
  ring

/-- Two equal poles after forgetting both flags. The Hodge correction is
pulled back from the remaining marked elliptic curve. -/
theorem markedCenter_eq (L : Laws U P) (H : TwoFlagLaws U P)
    (h : Coefficient) (w : Coefficientˣ) :
    markedCenter U P h w = normal P (4 * ((w : Coefficient)⁻¹)^4)
      (6 * ((w : Coefficient)⁻¹)^5 - 4 * h * ((w : Coefficient)⁻¹)^4) := by
  have hψ := psi_pow_zero P s₁ 0 2 (by decide)
  rw [pow_two] at hψ
  rw [markedCenter, U.projection_formula, U.projection_formula, flags_eq U P H L,
    normal, normal, sub_mul, one_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_one, hψ, smul_zero, smul_zero, add_zero, smul_smul,
    sub_smul, add_sub_assoc]
  congr 3
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow

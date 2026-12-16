/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStar
public import AxiomaticGW.GKM.Fixtures.EllipticPairTail
public import AxiomaticGW.GKM.EllipticPairForget

/-! # Original descendant powers at a two-marked elliptic center

Each unmarked leaf adds a flag with old power zero. A distal mark contributes
its moving cotangent weight. Two marks on a single leaf instead retain their
cotangents on the trivalent rational component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "λ₁" => ellipticBoundary N stable

/-- Extend the original powers by zero at an auxiliary flag. -/
def starLift {S : Type} (d : S → ℕ) : Option S → ℕ := fun t ↦ t.elim 0 d

/-- Both original powers live above the two forgetful maps. -/
def starCenterPower (h : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) : V :=
  U.push 1 _ stable (U.push 1 _ stable.option
    (C.forget 1 _ stable.option (C.forget 1 _ stable (1 - h • λ₁)) *
      (P.monomial 1 _ stable.option.option (starLift (starLift d)) *
        (flag P stable.option.option (some none) z * flag P stable.option.option none z))))

/-- The retained flag replaces the leaf marking j. Its power is the moving character. -/
def starRetainedPower (h : Coefficient) (z : Coefficientˣ) (j : Fin 2) (d : Fin 2 → ℕ) : V :=
  (z : Coefficient) ^ d j • U.push 1 _ stable (C.forget 1 _ stable (1 - h • λ₁) *
    (P.monomial 1 _ stable.option (starLift (Function.update d j 0)) *
      (flag P stable.option (some j) z * flag P stable.option none z)))

/-- A trivalent marked leaf carries both old powers before attachment. -/
def starTogetherPower (h : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) : V :=
  attach F P (d 0) (d 1) (C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)
    (U.push 1 _ stableArity
      (C.forget 1 _ stableArity (1 - h • ellipticBoundary N stableArity) *
        (flag P stableArity.option (some 0) z * flag P stableArity.option none z))))

/-- Extending the zero cotangent profile leaves all exponents zero. -/
theorem starLift_zero {S : Type} : starLift (0 : S → ℕ) = 0 := by
  funext t
  cases t <;> rfl

variable (h : Coefficient) (z : Coefficientˣ)

/-- The center at power zero is the original primary class. -/
theorem starCenterPower_zero : starCenterPower U N P h z 0 = starCenter U N P h z := by
  rw [starCenterPower, starLift_zero, starLift_zero, Pi.zero_def, P.monomial_zero, one_mul]
  rfl

/-- The retained flag at zero powers agrees with the primary class. -/
theorem starRetainedPower_zero (j : Fin 2) :
    starRetainedPower U N P h z j 0 = starRetained U N P h z j := by
  have hj : Function.update (0 : Fin 2 → ℕ) j 0 = 0 := Function.update_eq_self j _
  rw [starRetainedPower, hj, starLift_zero, Pi.zero_apply, Pi.zero_def, P.monomial_zero,
    one_mul, pow_zero, one_smul]
  rfl

/-- Two labels on the same leaf at power zero give the original attachment. -/
theorem starTogetherPower_zero : starTogetherPower U F N P h z 0 = starTogether U F N P h z :=
  rfl

/-- Neither the original nor the ancestor cotangent survives on the trivalent leaf. -/
theorem starTogetherPower_step (d : Fin 2 → ℕ) (i : Fin 2) :
    starTogetherPower U F N P h z (d + Pi.single i 1) -
      starTogetherPower U F N P h z d * P.psi 1 _ stable i = 0 := by
  rw [starTogetherPower, starTogetherPower, EllipticPairHodge.attach_mul_psi, sub_zero]
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) i with rfl | rfl
  · rw [Pi.add_apply, Pi.single_eq_same, EllipticPairHodge.attach_first_succ]
  · simp only [Pi.add_apply, Pi.single_eq_same, EllipticPairHodge.attach_second_succ]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

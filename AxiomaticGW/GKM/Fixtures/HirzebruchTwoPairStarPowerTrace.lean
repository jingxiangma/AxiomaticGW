/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerStep

/-! # Contracting the second section on the elliptic center

When the two forgotten flags meet the same original marking the exceptional
component is four-pointed. Both smoothing poles can contribute in degree one.
The extra term follows from the forgetful-square correction for kappa classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)
open PsiBoundaryExpansion

namespace StarPower

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (z : Coefficientˣ)

local notation "s" => stable
local notation "s₃" => stable.option
local notation "s₄" => stable.option.option
local notation "π₁" => U.push 1 _ s
local notation "π₂" => U.push 1 _ s₃
local notation "V" => C.H 1 (Fin 2)
local notation "u" => (z : Coefficient)⁻¹

/-- The intermediate class, with the first flag retained and the second forgotten. -/
def intermediate (d : Fin 2 → ℕ) : C.H 1 (Option (Fin 2)) :=
  firstPush U P s₃ none (starLift d) z

/-- Contribution from the section at i on the intermediate three-point curve. -/
def hit (i : Fin 2) (d : Fin 2 → ℕ) : V :=
  π₁ (tailPush F s i 1 * intermediate U P z d)

/-- The one-flag pushforward with no Hodge numerator. -/
def remaining (d : Fin 2 → ℕ) : V :=
  π₁ (P.monomial 1 _ s₃ (starLift d) * flag P s₃ none z)

variable {U F P} (L : Geometry U F N P)

include L

/-- The old cotangent differs by the section at i before the first push. -/
theorem intermediate_step (i : Fin 2) (d : Fin 2 → ℕ) :
    intermediate U P z (d + Pi.single i 1) -
      intermediate U P z d * P.psi 1 _ s₃ (some i) =
    if d i = 0 then u • (P.monomial 1 _ s₃ (starLift d) * flag P s₃ none z) else 0 := by
  rw [intermediate, intermediate, lift_add, first_step s₃ none _ z L (some i)
    (upstairs_section L (some i)) (Option.some_ne_none _)]
  rfl

private theorem push_new :
    π₂ (flag P s₄ none z) =
      C.forget 1 _ s (π₁ (flag P s₃ none z)) + u • flag P s₃ none z := by
  have k (n : ℕ) : π₂ (P.psi 1 _ s₄ none ^ (n + 1)) =
      C.forget 1 _ s (π₁ (P.psi 1 _ s₃ none ^ (n + 1))) + P.psi 1 _ s₃ none ^ n :=
    sub_eq_iff_eq_add.mp (L.Q.forget_kappa N P L.K L.hK L.T 1 _ s n).symm
  have h₁ : π₁ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s _ SetLike.GradedOne.one_mem
  have h₂ : π₂ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ s₃ _ SetLike.GradedOne.one_mem
  have h₄ := psi_pow_zero P s₃ none (3 + 1) (by decide)
  simp only [flag, show StableArity.dimension 1 (Option (Option (Fin 2))) = 4 by decide,
    show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val, map_add, map_smul,
    k, pow_zero, h₁, h₂, h₄, map_zero, smul_zero, smul_add, smul_smul,
    pow_succ' u]
  abel

/-- At zero old powers, either of the two poles can supply the degree of the
four-point component where both flags meet the chosen original mark. -/
theorem hit_zero (i : Fin 2) :
    hit U F P z i 0 = u • remaining U P z 0 + (2 * u ^ 3) • (1 : V) := by
  have ht := first_tip s₃ none 0 z L rfl (upstairs_section L none)
  rw [starLift_zero, Pi.zero_def, Pi.zero_def, P.monomial_zero, P.monomial_zero,
    one_mul, push_new z L] at ht
  have he := congrArg (fun a ↦ π₁ (a * tailPush F s i 1)) ht
  simp only [sub_mul, smul_mul_assoc, mul_assoc, newPsi_mul_tailPush, mul_zero, sub_zero,
    add_mul, one_mul, flag_section F P s i none (Or.inl rfl), map_add, map_smul,
    U.projection_formula, EllipticPairForget.push_section U F L.Q, mul_one] at he
  rw [hit, intermediate, starLift_zero, mul_comm (tailPush F s i 1), remaining, starLift_zero,
    Pi.zero_def, P.monomial_zero, one_mul]
  have hh := congrArg (fun v ↦ u • v) he
  simp only [smul_smul, inv_mul_cancel₀ (Units.ne_zero z), one_smul, smul_add] at hh
  rw [hh]
  simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
  ring

/-- Increasing a power either descends unchanged or kills the contribution
on the section. A second collision requires both earlier powers to vanish. -/
theorem hit_step (i j : Fin 2) (d : Fin 2 → ℕ) :
    hit U F P z i (d + Pi.single j 1) =
      (if j = i then 0 else P.psi 1 _ s j * hit U F P z i d) +
      if d j = 0 ∧ d i = 0 then u ^ 2 • P.monomial 1 _ s d else 0 := by
  rw [hit, sub_eq_iff_eq_add'.mp (intermediate_step z L j d), mul_add, map_add]
  apply congrArg₂ (· + ·)
  · rw [mul_comm (intermediate _ _ _ _), ← mul_assoc, mul_comm (tailPush F s i 1)]
    split
    · rename_i he
      rw [he, psi_self_mul_tailPush, zero_mul, map_zero]
    · rename_i he
      rw [psi_ne_mul_tailPush F P s i j he, mul_one, hit, ← U.projection_formula,
        ← mul_assoc, forget_mul_tailPush F L.T, mul_one]
  · by_cases hj : d j = 0
    · simp only [hj, true_and, if_true]
      rw [mul_smul_comm, mul_comm (tailPush F s i 1),
        mul_assoc, flag_section F P s i none (Or.inl rfl), mul_smul_comm, old_section,
        map_smul, map_smul, smul_smul, ← pow_two]
      split
      · rw [contract s L i (EllipticPairForget.push_section U F L.Q i), mul_one]
      · rw [map_zero, smul_zero]
    rw [if_neg hj, if_neg (fun he ↦ hj he.1), mul_zero, map_zero]

/-- The remaining pole obeys the usual one-section comparison. -/
theorem remaining_step (j : Fin 2) (d : Fin 2 → ℕ) :
    remaining U P z (d + Pi.single j 1) = P.psi 1 _ s j * remaining U P z d +
      if d j = 0 then u • P.monomial 1 _ s d else 0 := by
  have ht := EllipticPairForget.step U F N P L j 1 d z
  simp only [EllipticPairForget.retained, map_one, one_mul] at ht
  rw [mul_comm (P.psi 1 _ s j)]
  exact sub_eq_iff_eq_add'.mp ht

/-- With no old power at i the double collision contributes the degree-one
part of the two poles. Powers at the other marking pass to the remaining flag. -/
theorem hit_of_zero (i : Fin 2) (d : Fin 2 → ℕ) (hi : d i = 0) :
    hit U F P z i d =
      u • remaining U P z d + (2 * u ^ 3) • P.monomial 1 _ s d := by
  obtain ⟨j, hji⟩ := exists_ne i
  have eq : d = Pi.single j (d j) := by
    funext k
    by_cases hk : k = j
    · rw [hk, Pi.single_eq_same]
    have hki : k = i := by omega
    rw [Pi.single_eq_of_ne hk, hki, hi]
  rw [eq]
  generalize d j = n
  induction n with
  | zero =>
    rw [Pi.single_zero, hit_zero z L i, Pi.zero_def, P.monomial_zero]
  | succ n ih =>
    rw [Pi.single_add, hit_step z L i j, if_neg hji, Pi.single_eq_of_ne hji.symm, ih,
      remaining_step z L, P.monomial_add]
    simp only [P.monomial_single, pow_one, and_true]
    split <;> simp only [Algebra.smul_def, map_mul, map_ofNat, map_pow] <;> ring

/-- Exactly one old power at i can absorb the dimension of the four-point
component. Two or more powers there annihilate the section. -/
theorem hit_of_pos (i : Fin 2) (d : Fin 2 → ℕ) (hi : d i ≠ 0) :
    hit U F P z i d = if d i = 1 then
      u ^ 2 • P.monomial 1 _ s (Function.update d i 0) else 0 := by
  let e := Function.update d i (d i - 1)
  have hs : e + Pi.single i 1 = d := by
    funext k
    by_cases hk : k = i
    · rw [hk, Pi.add_apply, Pi.single_eq_same]
      simp only [e, Function.update_self]
      omega
    simp only [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero, e, Function.update_of_ne hk]
  have h := hit_step z L i i e
  simp only [hs, if_true, zero_add, and_self] at h
  rw [h]
  by_cases ht : d i = 1
  · have he : e = Function.update d i 0 := by
      unfold e
      rw [show d i - 1 = 0 by omega]
    rw [if_pos ht, he, Function.update_self, if_pos rfl]
  · have he : e i ≠ 0 := by
      simp only [e, Function.update_self]
      omega
    rw [if_neg ht, if_neg he]

end StarPower

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerData
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Restricting decorated smoothing poles to a contracted section

A section kills the cotangents of the colliding labels. The second pole
is carried to the base unchanged when its marking is distinct.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)
open PsiBoundaryExpansion GiventalRationalTailRestriction

namespace StarPower

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) {S : Type} [Fintype S] [DecidableEq S]

include L in
/-- Contracting the section of either forgotten label also works after relabelling. -/
theorem upstairs_section (i : Option (Fin 2)) :
    U.push 1 _ stable.option (tailPush F stable.option i 1) = 1 := by
  have hs : C.rename 1 _ _ stable.option.option stable.option.option
      (swapDoubleOption (Fin 2)) (tailPush F stable.option none 1) =
        tailPush F stable.option none 1 := by
    rw [tailPush_divisor, rename_divisor,
      ← divisor_reindex F (tailMainStable stable.option none) tailStable tailStable
        (Equiv.swap false true) (tailLabels none)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  have h := L.Q.contract_tail 1 _ stable 1
  rw [hs] at h
  let e := Equiv.swap (none : Option (Fin 2)) i
  have hp := DFunLike.congr_fun (C.forget_natural 1 _ _ stable.option stable.option e)
    (P.psi 1 _ stable.option none)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, forget_psi_eq F N P L.K L.hK, map_sub,
    P.rename_psi, Equiv.optionCongr_apply, Option.map_some] at hp
  have he : e none = i := Equiv.swap_apply_left _ _
  rw [he] at hp
  have hu := DFunLike.congr_fun (U.push_rename 1 _ _ stable.option stable.option e)
    (tailPush F stable.option none 1)
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← sub_right_inj.mp hp,
    h, map_one] using hu

variable (F P)

/-- A positive original power at the colliding label annihilates the
section. All other powers descend to the main component. -/
theorem old_section (s : StableArity 1 S) (i : S) (d : S → ℕ) (x : C.H 1 S) :
    P.monomial 1 _ s.option (starLift d) * tailPush F s i x =
      if d i = 0 then tailPush F s i (P.monomial 1 _ s d * x) else 0 := by
  simp only [PsiClasses.monomial, starLift, Fintype.prod_option, Option.elim_none,
    Option.elim_some, pow_zero, one_mul]
  by_cases hi : d i = 0
  · rw [if_pos hi]
    have aux (t : Finset S) :
        (∏ k ∈ t, P.psi 1 _ s.option (some k) ^ d k) * tailPush F s i x =
        tailPush F s i ((∏ k ∈ t, P.psi 1 _ s k ^ d k) * x) := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty, one_mul, one_mul]
      | @insert k t hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk, mul_assoc, mul_assoc, ih]
        by_cases he : k = i
        · rw [he, hi, pow_zero, pow_zero, one_mul, one_mul]
        exact psi_ne_pow_mul_tailPush F P s i k he _ _
    exact aux Finset.univ
  · rw [if_neg hi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_right_comm,
      show d i = d i - 1 + 1 by omega, pow_succ, mul_assoc _ _ (tailPush F s i x),
      psi_self_mul_tailPush, mul_zero, zero_mul]

/-- A smoothing pole on either colliding label reduces to its constant coefficient. -/
theorem flag_section (s : StableArity 1 S) (i : S) (k : Option S)
    (hk : k = none ∨ k = some i) (z : Coefficientˣ) (x : C.H 1 S) :
    flag P s.option k z * tailPush F s i x =
      (z : Coefficient)⁻¹ • tailPush F s i x := by
  rw [flag, Finset.sum_mul, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero, smul_mul_assoc, one_mul, Units.val_inv_eq_inv_val, pow_one]
  · intro n _ hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [smul_mul_assoc, pow_succ (P.psi _ _ _ _), mul_assoc]
    rcases hk with rfl | rfl
    · rw [newPsi_mul_tailPush, mul_zero, smul_zero]
    · rw [psi_self_mul_tailPush, mul_zero, smul_zero]

/-- A noncolliding smoothing pole descends with its original weight. -/
theorem flag_other (s : StableArity 1 S) (i j : S) (hji : j ≠ i)
    (z : Coefficientˣ) (x : C.H 1 S) :
    flag P s.option (some j) z * tailPush F s i x =
      tailPush F s i (flag P s j z * x) := by
  have hz : StableArity.dimension 1 (Option S) = StableArity.dimension 1 S + 1 := by
    unfold StableArity.dimension
    rw [Fintype.card_option]
    omega
  rw [flag, flag, hz, Finset.sum_range_succ, add_mul, smul_mul_assoc,
    psi_ne_pow_mul_tailPush F P s i j hji, psi_pow_zero P s j _ (Nat.lt_succ_self _),
    zero_mul, map_zero, smul_zero, add_zero, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mul_assoc, smul_mul_assoc, psi_ne_pow_mul_tailPush F P s i j hji, map_smul]

end StarPower

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

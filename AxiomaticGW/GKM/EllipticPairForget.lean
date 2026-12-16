/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairStabilization
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # The elliptic cover with both original marks retained

Forgetting the unmarked tip contracts the section at each old marking.
The cotangents at the flag and the chosen mark both vanish on its rational
three-point component. Only the constant flag term survives, and only if
the chosen marking has no earlier descendant power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairForget
open EquivariantCoefficients PsiBoundaryExpansion StableBridgeLocalization
open EllipticPairStabilization (stable)
open GenusOnePsi (stableArity)
open GiventalRationalTailRestriction

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The two old powers are taken upstairs, before the smoothing flag is forgotten. -/
def retained (D : C.H 1 (Fin 2)) (d : Fin 2 → ℕ) (w : Coefficientˣ) : C.H 1 (Fin 2) :=
  U.push 1 _ stable (C.forget 1 _ stable D *
    (P.monomial 1 _ stable.option (fun m ↦ m.elim 0 d) * flag P stable.option none w))

/-- Identify the section at either label with the contracted section of
the resolved forgetful square, switching the two rational labels back. -/
theorem push_section (Q : ForgetfulSquareCompatibility U F) (i : Fin 2) :
    U.push 1 _ stable (tailPush F stable i 1) = 1 := by
  let e := (finSuccEquiv' i).symm
  let z := C.rename 1 _ _ stableArity.option.option stableArity.option.option
    (swapDoubleOption (Fin 1)) (tailPush F stableArity.option none 1)
  have hs : C.rename 1 _ _ stableArity.option.option stable.option e.optionCongr z =
      tailPush F stable i 1 := by
    dsimp only [z]
    rw [tailPush_divisor, rename_divisor, rename_divisor, tailPush_divisor,
      ← divisor_reindex F (tailMainStable stable i) tailStable tailStable
        (Equiv.swap false true) (tailLabels i)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  have hu := congrArg (fun f ↦ f z) (U.push_rename 1 _ _ stableArity.option stable e)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hs] at hu
  have hz : U.push 1 _ stableArity.option z = 1 := Q.contract_tail 1 _ stableArity 1
  rw [hu, hz, map_one]

private theorem flag_section (i : Fin 2) (w : Coefficientˣ) :
    flag P stable.option none w * tailPush F stable i 1 =
      (w : Coefficient)⁻¹ • tailPush F stable i 1 := by
  rw [flag, Finset.sum_mul, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero, smul_mul_assoc, one_mul, Units.val_inv_eq_inv_val, pow_one]
  · intro k _ hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [smul_mul_assoc, pow_succ (P.psi _ _ _ _), mul_assoc, newPsi_mul_tailPush, mul_zero,
      smul_zero]

private theorem old_section (i : Fin 2) (d : Fin 2 → ℕ) :
    P.monomial 1 _ stable.option (fun m ↦ m.elim 0 d) * tailPush F stable i 1 =
      if d i = 0 then tailPush F stable i (P.monomial 1 _ stable d) else 0 := by
  have pair (j : Fin 2) (hj : j ≠ i) (a b : ℕ) :
      (P.psi 1 _ stable.option (some i) ^ a * P.psi 1 _ stable.option (some j) ^ b) *
        tailPush F stable i 1 =
      if a = 0 then tailPush F stable i (P.psi 1 _ stable i ^ a * P.psi 1 _ stable j ^ b)
      else 0 := by
    cases a with
    | zero =>
      rw [if_pos rfl, pow_zero, pow_zero, one_mul, one_mul,
        psi_ne_pow_mul_tailPush F P stable i j hj, mul_one]
    | succ a =>
      rw [if_neg (Nat.succ_ne_zero _), mul_right_comm, pow_succ,
        mul_assoc _ _ (tailPush F stable i 1), psi_self_mul_tailPush, mul_zero, zero_mul]
  simp only [PsiClasses.monomial, Fintype.prod_option, Option.elim_none, Option.elim_some,
    pow_zero, one_mul, Fin.prod_univ_two]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · exact pair 1 (by decide) _ _
  · rw [mul_comm (P.psi 1 _ stable.option (some 0) ^ _),
      mul_comm (P.psi 1 _ stable 0 ^ _)]
    exact pair 0 (by decide) _ _

private theorem old_increment (i : Fin 2) (d : Fin 2 → ℕ) :
    P.monomial 1 _ stable.option (fun m ↦ m.elim 0 (d + Pi.single i 1)) =
      P.psi 1 _ stable.option (some i) * P.monomial 1 _ stable.option (fun m ↦ m.elim 0 d) := by
  have hd : (fun m : Option (Fin 2) ↦ m.elim 0 (d + Pi.single i 1)) =
      (fun m : Option (Fin 2) ↦ m.elim 0 d) + Pi.single (some i) 1 := by
    funext m
    cases m with
    | none =>
      simp only [Pi.add_apply, Option.elim_none, Pi.single_eq_of_ne (Option.some_ne_none i).symm,
        zero_add]
    | some j => simp only [Pi.add_apply, Option.elim_some, Pi.single_apply, Option.some.injEq]
  rw [hd, P.monomial_add, P.monomial_single, pow_one, mul_comm]

/-- The descendant–ancestor correction for both retained markings. Pulling
the ancestor cotangent upstairs leaves exactly the section term. The flag
contributes its inverse weight with no further sign. -/
theorem step (L : EllipticPairVolumes.Geometry U F N P) (i : Fin 2)
    (D : C.H 1 (Fin 2)) (d : Fin 2 → ℕ) (w : Coefficientˣ) :
    retained U P D (d + Pi.single i 1) w - retained U P D d w * P.psi 1 _ stable i =
      if d i = 0 then (w : Coefficient)⁻¹ • (D * P.monomial 1 _ stable d) else 0 := by
  rw [retained, retained, U.projection_formula, U.projection_formula,
    mul_assoc D, ← mul_sub, mul_comm _ (P.psi 1 _ stable i), ← U.projection_formula, ← map_sub,
    old_increment, mul_assoc, ← sub_mul, forget_psi_eq F N P L.K L.hK,
    sub_sub_cancel, mul_comm (tailPush _ _ _ _), mul_assoc, flag_section, mul_smul_comm,
    old_section, map_smul, mul_smul_comm]
  split_ifs
  · have contract (a : C.H 1 (Fin 2)) : U.push 1 _ stable (tailPush F stable i a) = a := by
      have ht := forget_mul_tailPush F L.T stable i a 1
      rw [mul_one] at ht
      rw [← ht, U.projection_formula, push_section U F L.Q, mul_one]
    rw [contract]
  · rw [map_zero, mul_zero, smul_zero]

end AxiomaticGW.GKM.EllipticPairForget

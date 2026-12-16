/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleMoments
public import AxiomaticGW.GKM.GiventalGenusTwoDivisors
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Restriction of the unmarked genus-two divisors to the ordered handle

Both branch cotangents agree on the two-marked normalization. Their product
determines the logarithmic kappa on the one-marked elliptic base. The
Picard and Mumford equations then recover the two ordered boundary classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleMoments

open GiventalGenusTwoHandle (stable flagsStable)
open GiventalGenusTwoBoundary (kappa irr sep Picard)
open GiventalEllipticTwoFrame (handleStable)
open PsiBoundaryExpansion GiventalRationalTailRestriction
open GenusOnePsi (stableArity)
open StrataModule (basis)

local notation "s" => stable (Fin 0)
local notation "t" => flagsStable (Fin 0)
local notation "S" => Option (Option (Fin 0))

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) {P : PsiClasses C}

/-- The normalized elliptic Hodge line, represented by the ordered loop. -/
def line : C.H 1 S := algebraMap ℚ K (1 / 24) • N.push 0 _ t 1

/-- The unique rational tail carrying the two branch labels. -/
def tail : C.H 1 S := tailPush F handleStable none 1

private theorem swap_tail :
    C.rename 1 _ _ t t (swapDoubleOption (Fin 0)) (tail F) = tail F := by
  rw [tail, tailPush_divisor, rename_divisor,
    ← divisor_reindex F (tailMainStable handleStable none) tailStable tailStable
      (Equiv.swap false true) (tailLabels none)]
  apply divisor_eq
  rintro (_ | _) <;> rfl

private theorem swap_line :
    C.rename 1 _ _ t t (swapDoubleOption (Fin 0)) (line N) = line N := by
  have h := DFunLike.congr_fun (N.push_rename 0 _ _ t t (swapDoubleOption (Fin 0))) 1
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at h
  rw [line, map_smul, ← h]

variable {F N} (L : Geometry U F N P)
include L

private theorem forget_line :
    C.forget 1 _ handleStable (P.psi 1 _ handleStable none) = line N := by
  have h := DFunLike.congr_fun (N.push_rename 0 _ _ stableArity handleStable (finSuccEquiv 0)) 1
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at h
  have e := P.rename_psi 1 _ _ stableArity handleStable (finSuccEquiv 0) 0
  rw [L.psi, map_smul, ← h, finSuccEquiv_zero] at e
  rw [← e, map_smul, L.baseChange.nonseparating, map_one, map_one, line]

/-- Both flag cotangents are the Hodge line plus the unique tail. -/
theorem flag_psi (i : S) : P.psi 1 _ t i = line N + tail F := by
  have old : P.psi 1 _ t (some none) = line N + tail F := by
    rw [← forget_line L, forget_psi_eq F N P L.psiForget L.tail handleStable none,
      tail, sub_add_cancel]
  rcases i with _ | (_ | i)
  · have h := congrArg (C.rename 1 _ _ t t (swapDoubleOption (Fin 0))) old
    rw [P.rename_psi, map_add, swap_line, swap_tail] at h
    exact h
  · exact old
  · exact Fin.elim0 i

/-- The one-point kappa class agrees with its cotangent. Exchange the two
elliptic flags, then forget one using the dilaton identity. -/
theorem one_kappa :
    P.kappa U 1 _ handleStable 1 = P.psi 1 _ handleStable none := by
  have ht := congrArg (C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)) L.dilaton
  rw [P.kappa_rename, map_one, PsiClasses.kappa, zero_add, pow_one] at ht
  have hp : P.psi 1 _ t none ^ 2 =
      C.forget 1 _ handleStable (P.psi 1 _ handleStable none) * P.psi 1 _ t none := by
    rw [forget_line L, flag_psi L none, pow_two, add_mul, ← flag_psi L none,
      mul_comm (tail F), tail, newPsi_mul_tailPush, add_zero]
  change U.push 1 _ handleStable (P.psi 1 _ t none ^ 2) = _
  rw [hp, U.projection_formula, ht, mul_one]

/-- κ₁ gains the cotangent of the second branch upon forgetting that branch. -/
theorem flag_kappa :
    P.kappa U 1 _ t 1 = algebraMap ℚ K 2 • line N + tail F := by
  have hk := L.square.forget_kappa N P L.psiForget L.tail L.sectionLaw 1 _ handleStable 1
  rw [one_kappa L, forget_line L, pow_one, flag_psi L] at hk
  rw [sub_eq_iff_eq_add.mp hk.symm, ← add_assoc, map_ofNat, two_smul]

variable {Z : StrataRealization C 2 (Fin 0)} (R : Operations U P Z)
    (dual : Function.Injective (fun y : C.H 1 S ↦ fun z ↦ I.integrate 1 _ t (y * z)))

include R dual

/-- Pairing detection on the two-branch normalization upgrades the projection
formula to the class-level restriction of the first genus-two kappa class. -/
theorem handle_kappa :
    C.nonseparating 1 _ s (Z.map (basis kappa)) =
      algebraMap ℚ K 2 • line N + tail F := by
  rw [kappa, Z.map_kappaGenerator R.first U P s 1 (R.corolla.kappaGenerator 1)
    R.first_psi R.first_one, ← flag_kappa L]
  exact dual (funext (kappa_pair L 1))

variable (B : Picard Z) (hL : C.nonseparating 1 _ s B.hodge = line N)
include hL

/-- The raw irreducible self-restriction includes the contribution from
the four ordered collisions on the rational tail. -/
theorem handle_irr :
    C.nonseparating 1 _ s (Z.map (basis irr)) =
      algebraMap ℚ K 20 • line N - algebraMap ℚ K 4 • tail F := by
  rw [B.irr_eq, map_sub, map_smul, map_smul, hL, handle_kappa L R dual]
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- The ordered separating divisor restricts to two copies of the tail. -/
theorem handle_sep :
    C.nonseparating 1 _ s (Z.map (basis sep)) = algebraMap ℚ K 2 • tail F := by
  rw [B.sep_eq, map_sub, map_smul, map_smul, hL, handle_kappa L R dual]
  simp only [Algebra.smul_def, map_ofNat]
  ring

end AxiomaticGW.GKM.GiventalGenusTwoHandleMoments

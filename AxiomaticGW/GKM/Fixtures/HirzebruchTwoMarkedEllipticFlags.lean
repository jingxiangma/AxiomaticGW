/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedElliptic
import AxiomaticGW.GKM.UnstableTailLocalization

/-! # Forgetting the empty rational leaf of an elliptic split

In slots 8 and 9 one smoothing pole survives at the node. The other
flag is forgotten. Multiplying by the denominator of the surviving pole
leaves the one-flag kappa series and a single section correction. This
calculation uses no assertion that integration detects top classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedEllipticFlags

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request)
open EllipticPairVolumes (ellipticBoundary)
open GenusOnePsi (stableArity)
open HirzebruchTwoMarkedBoundary (forgetLeaf)
open HirzebruchTwoMarkedElliptic (Disjoint)
open HirzebruchTwoMarkedFlags (pole pole_eq)
open HirzebruchTwoWindow (TwoFlagLaws push_old)
open LoopSeparatingGysin (markedStable unmarkedStable)
open PsiBoundaryExpansion
open StableBridgeLocalization (flag flag_inverse)

local notation "X" => SurfaceTarget.hirzebruchOne

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)
    {A : Type} [Fintype A]

/-- The initial one is the section contribution. Each kappa comes from
a strictly positive power of the auxiliary smoothing flag. -/
def series (s : StableArity 1 (Option A)) (w : Coefficientˣ) : C.H 1 (Option A) :=
  (w : Coefficient)⁻¹ • (pole P s none w *
    (1 + ∑ k ∈ Finset.range (StableArity.dimension 1 (Option (Option A))),
      ((w : Coefficient)⁻¹ ^ k) • P.kappa U 1 _ s k))

private theorem rename_old {B : Type} [Fintype B] (b : StableArity 1 B)
    (s : StableArity 1 (Option A)) (l : B) (f : B ≃ Option A) (hf : f l = none)
    (h : U.push 1 _ b (P.psi 1 _ b.option (some l)) = 1) :
    U.push 1 _ s (P.psi 1 _ s.option (some none)) = 1 := by
  have hr := congrArg (fun m ↦ m (P.psi 1 _ b.option (some l))) (U.push_rename 1 _ _ b s f)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, P.rename_psi, h, map_one,
    Equiv.optionCongr_apply, Option.map_some, hf] at hr
  exact hr

variable {U P} {S : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (L : EllipticPairVolumes.Geometry U S N P)

include L in
private theorem old (s : StableArity 1 (Option A)) (hc : Fintype.card A ≤ 1) :
    U.push 1 _ s (P.psi 1 _ s.option (some none)) = 1 := by
  rcases (show Fintype.card A = 0 ∨ Fintype.card A = 1 by omega) with h | h
  · let f : Fin 1 ≃ Option A := Fintype.equivOfCardEq (by rw [Fintype.card_option, h]; decide)
    haveI : IsEmpty A := Fintype.card_eq_zero_iff.mp h
    exact rename_old U P stableArity s 0 f (Subsingleton.elim _ _) L.laws.old
  · let f : Fin 1 ≃ A := Fintype.equivOfCardEq (by rw [h]; decide)
    apply rename_old U P markedStable s none f.optionCongr rfl
    simpa only [pow_zero, zero_add, pow_one] using
      push_old U P (TwoFlagLaws.ofGeometry L) 0

private theorem pole_section {B : Type} [Fintype B] (P : PsiClasses C)
    (s : StableArity 1 B) (i : B) (w : Coefficientˣ) (x : C.H 1 B)
    (h : P.psi 1 _ s i * x = 0) : pole P s i w * x = x := by
  rw [pole, Finset.sum_mul, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _)), pow_zero, pow_zero, one_smul, one_mul]
  intro k _ hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [smul_mul_assoc, pow_succ (P.psi _ _ _ _), mul_assoc, h, mul_zero, smul_zero]

include L in
/-- Eliminate the proper push of the two poles, retaining the node flag. -/
theorem push_poles (s : StableArity 1 (Option A)) (hc : Fintype.card A ≤ 1)
    (w : Coefficientˣ) :
    U.push 1 _ s (pole P s.option (some none) w * pole P s.option none w) =
      series U P s w := by
  classical
  let t := (w : Coefficient)
  let D := tailPush S s none 1
  let a := pole P s.option (some none) w
  let b := pole P s.option none w
  let d := algebraMap Coefficient (C.H 1 (Option A)) t - P.psi 1 _ s none
  have pull := forget_psi_eq S N P L.K L.hK s none
  have section_push : U.push 1 _ s D = 1 := by
    have hz : U.push 1 _ s (C.forget 1 _ s (P.psi 1 _ s none)) = 0 := by
      rw [← mul_one (C.forget _ _ _ _), U.projection_formula,
        U.push_eq_zero_of_degree_zero 1 _ s 1 SetLike.GradedOne.one_mem, mul_zero]
    rw [pull, map_sub, old L s hc] at hz
    exact (sub_eq_zero.mp hz).symm
  have collision : D * (a * b) = D := by
    have ha : a * D = D := pole_section P _ _ _ _ (psi_self_mul_tailPush S P s none 1)
    have hb : b * D = D := pole_section P _ _ _ _ (newPsi_mul_tailPush S P s none 1)
    rw [mul_comm D, mul_assoc, hb, ha]
  have cancel : C.forget 1 _ s d * (a * b) = t • b + D := by
    dsimp only [d]
    rw [map_sub, AlgHom.commutes, pull, ← sub_add, add_mul, collision, ← mul_assoc]
    dsimp only [a, t]
    rw [pole_eq, mul_smul_comm, flag_inverse, smul_mul_assoc, one_mul]
  have aux : t • U.push 1 _ s b =
      ∑ k ∈ Finset.range (StableArity.dimension 1 (Option (Option A))),
        (t⁻¹ ^ k) • P.kappa U 1 _ s k := by
    dsimp only [b, t]
    rw [pole_eq, map_smul, UnstableTailLocalization.push_flag, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc, Units.val_inv_eq_inv_val, pow_succ' _ (k + 1),
      mul_inv_cancel_left₀ w.ne_zero, pow_succ', mul_inv_cancel_left₀ w.ne_zero]
  calc
    _ = flag P s none w * (d * U.push 1 _ s (a * b)) := by
      rw [← mul_assoc, mul_comm _ d, flag_inverse, one_mul]
    _ = _ := by
      rw [← U.projection_formula, cancel, map_add, map_smul, section_push, aux, add_comm,
        series, pole_eq, smul_mul_assoc, smul_smul, inv_mul_cancel₀ w.ne_zero, one_smul]

variable {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicEllipticSources.Geometry X F P I)
    (hu : F.unit = Pi.single (request X).unitIndex 1)

include hu in
/-- Slots 8 and 9 as a Hodge numerator times a polynomial in psi and kappa. -/
theorem forgetLeaf_eq (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 (Option A))
    (hc : Fintype.card A ≤ 1) (w : Coefficientˣ) :
    forgetLeaf G.forget P F s i w =
      (1 - ((request X).tangentSum i / (request X).euler i) • ellipticBoundary G.irr s) *
        series G.forget P s w := by
  rw [HirzebruchTwoMarkedElliptic.forgetLeaf_eq G hu i h s hc w, push_poles G.curves s hc]

local notation "ψ₁" => P.psi 1 _ unmarkedStable none
local notation "ψ₂" => P.psi 1 _ markedStable none
local notation "κ" => P.kappa U 1 _ markedStable

include L in
private theorem kappa_one : P.kappa U 1 _ stableArity 0 = 1 := by
  simpa only [PsiClasses.kappa, zero_add, pow_one] using L.laws.new

include L in
/-- Slot 8. After forgetting the leaf only the attaching node remains. -/
theorem series_unmarked (w : Coefficientˣ) :
    series U P unmarkedStable w =
      (2 * (w : Coefficient)⁻¹) • 1 + (3 * (w : Coefficient)⁻¹ ^ 2) • ψ₁ := by
  let f := finSuccEquiv 0
  have k0 := P.kappa_rename U 1 _ _ stableArity unmarkedStable f 0
  have k1 := P.kappa_rename U 1 _ _ stableArity unmarkedStable f 1
  rw [kappa_one L, map_one] at k0
  rw [L.laws.kappa, P.rename_psi, show f 0 = none from rfl] at k1
  have hz : ψ₁ ^ 2 = 0 :=
    StableBridgeLocalization.psi_pow_zero P unmarkedStable none 2 (by decide)
  rw [series, pole, show StableArity.dimension 1 (Option (Option (Fin 0))) = 2 by decide,
    show StableArity.dimension 1 (Option (Fin 0)) = 1 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.reduceAdd, ← k0, ← k1, Algebra.smul_def, map_mul, map_pow, map_ofNat]
  linear_combination (algebraMap Coefficient _ (w : Coefficient)⁻¹) ^ 3 * hz

private theorem past_dimension (i j : ℕ) (h : 2 < i + j) : ψ₂ ^ i * κ j = 0 := by
  apply C.eq_zero_of_dimension_lt 1 _ markedStable (i + j)
  · apply SetLike.mul_mem_graded _ (P.kappa_degree U 1 _ markedStable j)
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded i
      (P.psi_degree 1 _ markedStable none)
  · exact h

include L in
/-- Slot 9. Keep the degree-two classes distinct, without any top-degree
detection hypothesis or passage to their integrals. -/
theorem series_marked (w : Coefficientˣ) :
    series U P markedStable w =
      (3 * (w : Coefficient)⁻¹) • 1 + ((w : Coefficient)⁻¹ ^ 2) • (3 * ψ₂ + κ 1) +
        ((w : Coefficient)⁻¹ ^ 3) • (3 * ψ₂ ^ 2 + ψ₂ * κ 1 + κ 2) := by
  have k0 : κ 0 = 2 := by
    have h := L.Q.forget_kappa N P L.K L.hK L.T 1 _ stableArity 0
    rw [kappa_one L, map_one, pow_zero] at h
    exact (eq_sub_iff_add_eq.mp h).symm.trans one_add_one_eq_two
  have h12 : ψ₂ * κ 2 = 0 := by
    simpa only [pow_one] using past_dimension (U := U) (P := P) 1 2 (by decide)
  have h21 := past_dimension (U := U) (P := P) 2 1 (by decide)
  have h22 := past_dimension (U := U) (P := P) 2 2 (by decide)
  rw [series, pole, show StableArity.dimension 1 (Option (Option (Fin 1))) = 3 by decide,
    show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.reduceAdd, k0, Algebra.smul_def, map_mul, map_pow, map_ofNat]
  let u := algebraMap Coefficient (C.H 1 (Option (Fin 1))) (w : Coefficient)⁻¹
  linear_combination u ^ 4 * h12 + u ^ 4 * h21 + u ^ 5 * h22

end AxiomaticGW.GKM.HirzebruchTwoMarkedEllipticFlags

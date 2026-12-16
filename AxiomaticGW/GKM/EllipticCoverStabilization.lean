/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.StableLocusStabilization
public import AxiomaticGW.GKM.StableBridgeLocalization
public import AxiomaticGW.Tautological.GenusOnePsi

/-! # Stabilization at a one-flag elliptic vertex with one retained marking

A distal marking becomes the flag itself. Otherwise the old mark stays on the
elliptic component and we properly forget its flag. The elliptic Hodge line on
the base is represented by the original cotangent and pulls back on adding the
flag. Its square vanishes. The normalized surface Hodge factor thus has the
form `1 - h • ψ` with `h` the sum of the reciprocal tangent characters.

All moving factors, including the sign and descendant character at a distal
mark, remain external. The finite flag expansions agree with the existing
smoothing inverse for every nonzero weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverStabilization
open EquivariantCoefficients
open GenusOnePsi (stableArity)
open PsiBoundaryExpansion StableBridgeLocalization

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- A class expressed in terms of the fundamental class and the original cotangent. -/
def normal (a b : Coefficient) : C.H 1 (Fin 1) :=
  a • 1 + b • P.psi 1 (Fin 1) stableArity 0

theorem normal_add (a b c d : Coefficient) :
    normal P a b + normal P c d = normal P (a + c) (b + d) := by
  rw [normal, normal, normal, add_smul, add_smul, add_add_add_comm]

theorem normal_smul (t a b : Coefficient) :
    t • normal P a b = normal P (t * a) (t * b) := by
  rw [normal, normal, smul_add, smul_smul, smul_smul]

theorem integrate_normal
    (vol : I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) = 1 / 24)
    (a b : Coefficient) :
    I.integrate 1 (Fin 1) stableArity (normal P a b) = b / 24 := by
  rw [normal, map_add, map_smul, map_smul, vol,
    I.integrate_of_degree_ne 1 _ stableArity 0 1 SetLike.GradedOne.one_mem (by decide),
    smul_zero, zero_add, smul_eq_mul, ← mul_div_assoc, mul_one]

/-- The elliptic flag becomes the unique marking when the marked end contracts. -/
def marked (h w : Coefficient) : C.H 1 (Fin 1) :=
  let ψ := P.psi 1 (Fin 1) stableArity 0
  (1 - h • ψ) * (w⁻¹ • 1 + (w⁻¹)^2 • ψ)

/-- With an unmarked end the old marking has the original upstairs cotangent.
The normalized Hodge class is pulled back separately along the forgetting map. -/
def unmarked (h w : Coefficient) (m : ℕ) : C.H 1 (Fin 1) :=
  let a := P.psi 1 (Option (Fin 1)) stableArity.option (some 0)
  let b := P.psi 1 (Option (Fin 1)) stableArity.option none
  U.push 1 (Fin 1) stableArity
    (C.forget 1 (Fin 1) stableArity (1 - h • P.psi 1 (Fin 1) stableArity 0) *
      (a ^ m * (w⁻¹ • 1 + (w⁻¹)^2 • b + (w⁻¹)^3 • b^2)))

theorem marked_flag (h : Coefficient) (w : Coefficientˣ) :
    marked P h w = (1 - h • P.psi 1 (Fin 1) stableArity 0) * flag P stableArity 0 w := by
  rw [marked, flag]
  rw [show StableArity.dimension 1 (Fin 1) = 1 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val]

theorem unmarked_flag (h : Coefficient) (w : Coefficientˣ) (m : ℕ) :
    unmarked U P h w m =
      U.push 1 (Fin 1) stableArity
        (C.forget 1 (Fin 1) stableArity (1 - h • P.psi 1 (Fin 1) stableArity 0) *
          (P.psi 1 (Option (Fin 1)) stableArity.option (some 0) ^ m *
            flag P stableArity.option none w)) := by
  rw [unmarked, flag]
  rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val]

/-- The degree-zero part of an elliptic vertex after forgetting its flag. -/
def constant (w : Coefficient) : ℕ → Coefficient
  | 0 => (w⁻¹)^2
  | 1 => w⁻¹
  | _ => 0

/-- The coefficient of the original cotangent after forgetting the flag. -/
def linear (h w : Coefficient) : ℕ → Coefficient
  | 0 => (w⁻¹)^3 - h * (w⁻¹)^2
  | 1 => (w⁻¹)^2 - h * w⁻¹
  | 2 => w⁻¹
  | _ => 0

private theorem hodge_mul (h a b : Coefficient) :
    (1 - h • P.psi 1 (Fin 1) stableArity 0) * normal P a b =
      normal P a (b - h * a) := by
  have hz := psi_pow_zero P stableArity 0 2 (by decide)
  rw [pow_two] at hz
  rw [sub_mul, one_mul, normal, normal, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_one, hz, smul_zero, smul_zero, add_zero, smul_smul,
    sub_smul, add_sub_assoc]

theorem marked_eq (h w : Coefficient) :
    marked P h w = normal P w⁻¹ ((w⁻¹)^2 - h * w⁻¹) :=
  hodge_mul P _ _ _

/-- The one- and two-cotangent identities on the universal elliptic curve.
They follow from the labelled gluing and forgetful formulas in `Laws.of_operations`. -/
structure Laws : Prop where
  old : U.push 1 (Fin 1) stableArity
    (P.psi 1 (Option (Fin 1)) stableArity.option (some 0)) = 1
  new : U.push 1 (Fin 1) stableArity
    (P.psi 1 (Option (Fin 1)) stableArity.option none) = 1
  kappa : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0
  old_square : P.psi 1 (Option (Fin 1)) stableArity.option (some 0) ^ 2 =
    C.forget 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) *
      P.psi 1 (Option (Fin 1)) stableArity.option (some 0)
  mixed : P.psi 1 (Option (Fin 1)) stableArity.option (some 0) *
      P.psi 1 (Option (Fin 1)) stableArity.option none =
    C.forget 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) *
      P.psi 1 (Option (Fin 1)) stableArity.option none

/-- A retained stable-map descendant is evaluated before forgetting the smoothing flag. -/
theorem unmarked_eq (L : Laws U P) (h w : Coefficient) (m : ℕ) :
    unmarked U P h w m = normal P (constant w m) (linear h w m) := by
  let a := P.psi 1 (Option (Fin 1)) stableArity.option (some 0)
  let b := P.psi 1 (Option (Fin 1)) stableArity.option none
  let ψ := P.psi 1 (Fin 1) stableArity 0
  let π := U.push 1 (Fin 1) stableArity
  have unit : π 1 = 0 :=
    U.push_eq_zero_of_degree_zero 1 _ stableArity _ SetLike.GradedOne.one_mem
  have flag2 : π (b^2) = ψ := L.kappa
  have old2 : π (a^2) = ψ := by
    dsimp only [π, a, ψ]
    rw [L.old_square, U.projection_formula, L.old, mul_one]
  have mixed : π (a*b) = ψ := by
    dsimp only [π, a, b, ψ]
    rw [L.mixed, U.projection_formula, L.new, mul_one]
  have vanishes (k l : ℕ) (hl : 2 < k+l) : a^k * b^l = 0 := by
    have ha : a^k ∈ (C.H 1 (Option (Fin 1))).degree k := by
      simpa only [smul_eq_mul, mul_one] using
        SetLike.pow_mem_graded k (P.psi_degree 1 _ stableArity.option (some 0))
    have hb : b^l ∈ (C.H 1 (Option (Fin 1))).degree l := by
      simpa only [smul_eq_mul, mul_one] using
        SetLike.pow_mem_graded l (P.psi_degree 1 _ stableArity.option none)
    exact C.eq_zero_of_dimension_lt 1 _ stableArity.option (k+l) _
      (SetLike.mul_mem_graded ha hb) (by
        rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
        exact hl)
  have calc_push :
      unmarked U P h w m = (1 - h • ψ) *
        (w⁻¹ • π (a ^ m) + (w⁻¹)^2 • π (a ^ m * b) + (w⁻¹)^3 • π (a ^ m * b^2)) := by
    simp only [unmarked, U.projection_formula, mul_add, mul_smul_comm, mul_one, map_add, map_smul,
      π, a, b, ψ]
  rw [calc_push]
  match m with
  | 0 =>
    have nb : π b = 1 := L.new
    rw [pow_zero, unit, smul_zero, zero_add, one_mul, one_mul, nb, flag2]
    exact hodge_mul P h _ _
  | 1 =>
    have oa : π a = 1 := L.old
    have vanish := vanishes 1 2 (by decide)
    rw [pow_one] at vanish
    rw [pow_one, oa, mixed, vanish, map_zero, smul_zero, add_zero]
    exact hodge_mul P h _ _
  | 2 =>
    have vanish := vanishes 2 1 (by decide)
    rw [pow_one] at vanish
    rw [old2, vanish, vanishes 2 2 (by decide), map_zero, smul_zero, smul_zero,
      add_zero, add_zero]
    simpa only [constant, linear, normal, smul_eq_mul, zero_smul, zero_add,
      mul_zero, sub_zero] using
      hodge_mul P h 0 w⁻¹
  | k + 3 =>
    have hz : a^(k+3) = 0 := psi_pow_zero P stableArity.option _ _ (by
      rw [show StableArity.dimension 1 (Option (Fin 1)) = 2 by decide]
      omega)
    rw [hz]
    simp only [constant, linear, normal, zero_mul, map_zero, smul_zero, add_zero,
      mul_zero, zero_smul]

/-- The elliptic cotangent has volume one twenty-fourth in raw gluing conventions. -/
theorem cotangent_volume (N : NonseparatingPushforward C I)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (hv : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) = 1 / 24 := by
  rw [hp, map_smul, N.integrate_push, hv, smul_eq_mul, mul_one]

/-- A single nonzero test detects the scalar class in connected degree zero. -/
private theorem detect_unit (D : ConnectedDegreeZero C)
    (vol : I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) = 1 / 24)
    (a : C.H 1 (Fin 1)) (ha : a ∈ (C.H 1 (Fin 1)).degree 0)
    (test : I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0 * a) = 1 / 24) :
    a = 1 := by
  let e := D.degreeZeroEquiv 1 (Fin 1) stableArity
  let b := e ⟨a, ha⟩
  have hb : algebraMap Coefficient (C.H 1 (Fin 1)) b = a := by
    have hs := e.symm.commutes (e ⟨a, ha⟩)
    rw [Algebra.algebraMap_self_apply, e.symm_apply_apply] at hs
    exact congrArg Subtype.val hs.symm
  rw [← hb, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, vol,
    smul_eq_mul] at test
  have one : b = 1 := mul_right_cancel₀ (by norm_num : (1 / 24 : Coefficient) ≠ 0)
    (test.trans (one_mul _).symm)
  rw [← hb, one, map_one]

/-- The two cotangents have the same pairing against the pulled-back Hodge line.
The pullback is symmetric because both markings are external on the raw loop. -/
private theorem swap_test (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (G : GluingForgetfulCompatibility F N)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    let ψ := P.psi 1 (Fin 1) stableArity 0
    I.integrate 1 (Fin 1) stableArity
        (ψ * U.push 1 (Fin 1) stableArity (P.psi 1 _ stableArity.option none)) =
      I.integrate 1 (Fin 1) stableArity
        (ψ * U.push 1 (Fin 1) stableArity (P.psi 1 _ stableArity.option (some 0))) := by
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none (some 0)
  let ρ := C.rename 1 _ _ stableArity.option stableArity.option σ
  have hr : ρ (N.push 0 _ stableArity.option 1) = N.push 0 _ stableArity.option 1 := by
    have h := congrArg (fun f ↦ f 1)
      (N.push_rename 0 _ _ stableArity.option stableArity.option σ)
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at h
    exact h.symm
  dsimp only
  rw [← U.projection_formula, ← U.projection_formula, U.integrate_push, U.integrate_push,
    hp, map_smul, G.nonseparating, map_one, map_one,
    ← I.integrate_rename 1 _ _ stableArity.option stableArity.option σ,
    map_mul, map_smul, hr, P.rename_psi, show σ none = some 0 from Equiv.swap_apply_left ..]

/-- The old cotangent is a pullback plus the trivalent rational tail. Contracting
that tail has volume one, and swapping the two labels computes the new cotangent.
This derives κ₀ = 1 without a separate dilaton normalization. -/
theorem Laws.of_operations (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (D : ConnectedDegreeZero C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (T : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (hv : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) : Laws U P := by
  have vt : I.integrate 0 (Option Bool) tailStable 1 = 1 := by
    let e : Option Bool ≃ Option (Option (Fin 1)) := Fintype.equivOfCardEq (by decide)
    rw [← I.integrate_rename 0 _ _ tailStable (StableArity.double_option_iff.mpr stableArity) e,
      map_one, hv]
  have vol := cotangent_volume P N hp hv
  have pull := forget_psi_eq F N P K hK stableArity 0
  have old : U.push 1 (Fin 1) stableArity
      (P.psi 1 _ stableArity.option (some 0)) = 1 := by
    refine detect_unit P D vol _ (U.push_degree _ _ _ 0 _ (P.psi_degree _ _ _ _)) ?_
    have hzero : U.push 1 (Fin 1) stableArity 1 = 0 :=
      U.push_eq_zero_of_degree_zero 1 _ stableArity 1 SetLike.GradedOne.one_mem
    have hpull : U.push 1 (Fin 1) stableArity
        (C.forget 1 (Fin 1) stableArity (P.psi 1 _ stableArity 0)) = 0 := by
      rw [← mul_one (C.forget _ _ _ _), U.projection_formula, hzero, mul_zero]
    rw [← eq_sub_iff_add_eq.mp pull, map_add, hpull, zero_add,
      StableLocusStabilization.contract_tip_test U F T vt, mul_one, vol]
  refine ⟨old, ?_, hk, ?_, ?_⟩
  · refine detect_unit P D vol _ (U.push_degree _ _ _ 0 _ (P.psi_degree _ _ _ _)) ?_
    rw [swap_test U P F N G hp, old, mul_one, vol]
  · rw [pull, sub_mul, mul_comm (tailPush _ _ _ _), psi_self_mul_tailPush, sub_zero, pow_two]
  · rw [pull, sub_mul, mul_comm (tailPush _ _ _ _), newPsi_mul_tailPush, sub_zero]

open HodgeCohFT

/-- The two tangent factors of the imported Hodge theory reduce to the normalized
elliptic factor. Identifying the Hodge line with the cotangent at the unique mark
is the geometric input; the rank bound and square-zero identity do the rest. -/
theorem tangent_twist (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (u : Fin 2 → Coefficientˣ) :
    (tangentTwist H u).value 1 (Fin 1) stableArity =
      1 - ((u 0 : Coefficient)⁻¹ + (u 1 : Coefficient)⁻¹) • P.psi 1 _ stableArity 0 := by
  have ev (t : Coefficient) :
      (evaluate H (-t)).value 1 (Fin 1) stableArity = 1 - t • P.psi 1 _ stableArity 0 := by
    change (H.total 1 (Fin 1) stableArity).eval _ = _
    rw [_root_.Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (H.rank 1 _ _))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      H.constant, pow_one, hL, Algebra.smul_def, map_neg, mul_neg, sub_eq_add_neg]
    rw [mul_comm (P.psi _ _ _ _)]
  have hz := psi_pow_zero P stableArity 0 2 (by decide)
  rw [pow_two] at hz
  simp only [tangentTwist, Fin.prod_univ_two, Units.val_inv_eq_inv_val, ev]
  rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, hz,
    smul_zero, smul_zero, sub_zero, sub_sub, add_comm, add_smul]

/-- Interpretation of the marked-tip class directly in the surface Hodge theory. -/
theorem marked_twist (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (u : Fin 2 → Coefficientˣ) (w : Coefficientˣ) :
    marked P ((u 0 : Coefficient)⁻¹ + (u 1 : Coefficient)⁻¹) w =
      (tangentTwist H u).value 1 (Fin 1) stableArity * flag P stableArity 0 w := by
  rw [marked_flag, tangent_twist P H hL]

/-- The same identification at one marking suffices for the unmarked tip by
forgetful naturality of the Hodge polynomial. -/
theorem unmarked_twist (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (u : Fin 2 → Coefficientˣ) (w : Coefficientˣ) (m : ℕ) :
    unmarked U P ((u 0 : Coefficient)⁻¹ + (u 1 : Coefficient)⁻¹) w m =
      U.push 1 (Fin 1) stableArity
        ((tangentTwist H u).value 1 _ stableArity.option *
          (P.psi 1 _ stableArity.option (some 0) ^ m * flag P stableArity.option none w)) := by
  rw [unmarked_flag, ← tangent_twist P H hL, (tangentTwist H u).forget]

end AxiomaticGW.GKM.EllipticCoverStabilization

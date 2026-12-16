/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairStabilization
import AxiomaticGW.GKM.EllipticPairForget
import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
import AxiomaticGW.GKM.Fixtures.EllipticPairTailGeometry
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Equal smoothing poles on the two-marked elliptic curve

When two unmarked leaves meet the elliptic center both flags are forgotten.
A marked leaf instead leaves its flag as one of the two retained markings.
Compute the coefficients before inserting the Hodge numerator. Only the
last power of the forgotten flag needs detection by the top integral.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients PsiBoundaryExpansion
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag psi_pow_zero)
open GiventalRationalTailRestriction

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C} (L : Geometry U F N P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, I.integrate 1 _ stable z = 0 → z = 0)

local notation "s" => stable
local notation "y" => P.psi 1 _ stable.option none
local notation "a" => P.psi 1 _ stable.option.option (some none)
local notation "b" => P.psi 1 _ stable.option.option none
local notation "π₁" => U.push 1 _ stable
local notation "π₂" => U.push 1 _ stable.option
local notation "ψ" => P.psi 1 _ stable
local notation "κ" => P.kappa U 1 _ stable 1

include L

/-- Both old cotangents on the base have the same divisor class. -/
theorem psi_eq (i : Fin 2) : ψ i = ψ 0 :=
  (EllipticPairTailGeometry.psi U F N P L i).trans (EllipticPairTailGeometry.psi U F N P L 0).symm

/-- A Hodge factor against the first cotangent is already the point class
in units of the first cotangent squared. -/
theorem boundary_psi : ellipticBoundary N s * ψ 0 = ψ 0 ^ 2 := by
  rw [pow_two, ← sub_eq_of_eq_add (EllipticPairTailGeometry.psi U F N P L 0),
    sub_mul, EllipticPairHodge.attach_mul_psi, sub_zero]

/-- Multiplication of the first kappa class by either marked cotangent. -/
theorem kappa_psi (i : Fin 2) : κ * ψ i = 2 * ψ 0 ^ 2 := by
  rw [psi_eq L i, EllipticPairTailGeometry.kappa U F N P L, add_mul,
    boundary_psi L, ← pow_two, two_mul]

/-- The kappa-square correction follows from the Hodge square and the section. -/
theorem kappa_square : κ ^ 2 = 3 * ψ 0 ^ 2 := by
  rw [EllipticPairTailGeometry.kappa U F N P L, add_sq, EllipticPairVolumes.square_zero F N L.G,
    mul_assoc, boundary_psi L]
  ring

include detect in
/-- The last forgotten power gives κ₂, identified by its top integral. -/
theorem kappa_two : P.kappa U 1 _ stable 2 = ψ 0 ^ 2 := by
  apply sub_eq_zero.mp
  apply detect
  · rw [pow_two]
    exact ((C.H 1 (Fin 2)).degree 2).sub_mem (P.kappa_degree U 1 _ stable 2)
      (SetLike.mul_mem_graded (P.psi_degree 1 _ stable 0) (P.psi_degree 1 _ stable 0))
  have hv := EllipticPairVolumes.integral U F N P L stable.option (Pi.single none 3) 0 (by decide)
  rw [P.monomial_single, pow_zero, mul_one, show moment
    (Pi.single none 3 : Option (Fin 2) → ℕ) 0 = 1 by decide, Nat.cast_one] at hv
  rw [map_sub, pow_two, EllipticPairClassicalComparison.pair L,
    PsiClasses.kappa, U.integrate_push, hv, sub_self]

include detect in
/-- Every power of a single forgotten smoothing flag. -/
theorem push_flag (i : ℕ) :
    π₁ (y ^ i) = match i with
      | 1 => 2
      | 2 => κ
      | 3 => ψ 0 ^ 2
      | _ => 0 := by
  match i with
  | 0 =>
    rw [pow_zero]
    exact U.push_eq_zero_of_degree_zero 1 _ s _ SetLike.GradedOne.one_mem
  | 1 => exact EllipticPairPrimaryTop.kappa_zero U F N P L
  | 2 => rfl
  | 3 => exact kappa_two L detect
  | i+4 =>
    rw [psi_pow_zero P stable.option none _ (by
      rw [show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
      omega), map_zero]
    rfl

private theorem forget_old {S : Type} [Fintype S] [DecidableEq S]
    (h : StableArity 1 S) (l : S) (ht : U.push 1 _ h (tailPush F h l 1) = 1) (i : ℕ) :
    U.push 1 _ h (P.psi 1 _ h.option (some l) ^ (i+1)) = P.psi 1 _ h l ^ i := by
  have hc := forget_psi_pow_succ F N P L.K L.hK L.T h l i
  have hz : U.push 1 _ h 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ h _ SetLike.GradedOne.one_mem
  have htail := forget_mul_tailPush F L.T h l (P.psi 1 _ h l ^ i) 1
  rw [mul_one] at htail
  rw [sub_eq_iff_eq_add.mp hc.symm, map_add, ← htail, U.projection_formula, ht, mul_one,
    ← mul_one (C.forget 1 _ h _), U.projection_formula, hz, mul_zero, zero_add]

private theorem forget_new {S : Type} [Fintype S]
    (h : StableArity 1 S) (l : S) (i j : ℕ) :
    U.push 1 _ h (P.psi 1 _ h.option (some l) ^ i * P.psi 1 _ h.option none ^ (j+1)) =
      P.psi 1 _ h l ^ i * P.kappa U 1 _ h j := by
  classical
  rw [PsiClasses.kappa, ← U.projection_formula]
  cases i with
  | zero => rw [pow_zero, pow_zero, map_one]
  | succ i =>
    rw [forget_psi_pow_succ F N P L.K L.hK L.T h l i, sub_mul,
      mul_comm (tailPush _ _ _ _), pow_succ (P.psi _ _ _ none) j,
      mul_assoc _ (P.psi _ _ _ none) (tailPush _ _ _ _), newPsi_mul_tailPush, mul_zero, sub_zero]

private theorem center_section : π₂ (tailPush F stable.option none 1) = 1 := by
  have hswap : C.rename 1 _ _ stable.option.option stable.option.option
      (swapDoubleOption (Fin 2)) (tailPush F stable.option none 1) =
        tailPush F stable.option none 1 := by
    rw [tailPush_divisor, rename_divisor,
      ← divisor_reindex F (tailMainStable stable.option none) tailStable tailStable
        (Equiv.swap false true) (tailLabels none)]
    apply divisor_eq
    rintro (_ | _) <;> rfl
  simpa only [hswap] using L.Q.contract_tail 1 _ stable 1

/-- When the last smoothing flag has positive power, the double push is a
product of kappa classes plus the correction from the resolved square. -/
theorem center_new (i j : ℕ) :
    π₁ (π₂ (a ^ i * b ^ (j+1))) =
      π₁ (y ^ (j+1)) * π₁ (y ^ i) + π₁ (y ^ (j+i)) := by
  have hk := L.Q.forget_kappa N P L.K L.hK L.T 1 _ stable j
  rw [forget_new L stable.option none, mul_comm (y ^ i),
    sub_eq_iff_eq_add.mp hk.symm, add_mul, map_add, U.projection_formula, ← pow_add]
  rfl

omit L in
private theorem past_dimension {S : Type} [Fintype S] (P : PsiClasses C)
    (h : StableArity 1 S) (l m : S) (i j : ℕ) (hd : StableArity.dimension 1 S < i + j) :
    P.psi 1 _ h l ^ i * P.psi 1 _ h m ^ j = 0 := by
  apply C.eq_zero_of_dimension_lt 1 _ h (i+j) _ _ hd
  simpa only [smul_eq_mul, mul_one] using
    SetLike.mul_mem_graded (SetLike.pow_mem_graded i (P.psi_degree 1 _ h l))
      (SetLike.pow_mem_graded j (P.psi_degree 1 _ h m))


include detect

/-- Equal poles with one flag retained at label l and the other forgotten.
The total power on the three-marked curve fixes the output degree. -/
theorem push_retained (l : Fin 2) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), π₁ (P.psi 1 _ stable.option (some l) ^ i * y ^ (n-i))) =
      match n with
      | 1 => 3
      | 2 => 3 * ψ l + κ
      | 3 => 6 * ψ 0 ^ 2
      | _ => 0 := by
  by_cases hn : 3 < n
  · have hz (i : ℕ) :
        P.psi 1 _ stable.option (some l) ^ i * y ^ (n-i) = 0 := by
      apply past_dimension
      rw [show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 4 m] at hz ⊢
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hz, map_zero]
  have ho := forget_old L stable l (EllipticPairForget.push_section U F L.Q l)
  have hz : π₁ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ stable _ SetLike.GradedOne.one_mem
  have hp : ψ 0 * κ = 2 * ψ 0 ^ 2 := (mul_comm _ _).trans (kappa_psi L 0)
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add,
      forget_new L stable l] <;>
    simp only [pow_zero, mul_one, ho, hz, EllipticPairPrimaryTop.kappa_zero U F N P L,
      kappa_two L detect] <;>
    simp only [pow_one, hp, psi_eq L l, one_mul] <;> ring

/-- Both flags are forgotten. The old-flag section is needed at power zero
of the second flag, including the asymmetric end terms on each diagonal. -/
theorem push_center (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), π₁ (π₂ (a ^ i * b ^ (n-i)))) =
      match n with
      | 2 => 10
      | 3 => 8 * κ
      | 4 => 12 * ψ 0 ^ 2
      | _ => 0 := by
  by_cases hn : 4 < n
  · have hz (i : ℕ) : a ^ i * b ^ (n-i) = 0 := by
      apply past_dimension
      rw [show StableArity.dimension 1 (Option (Option (Fin 2))) = 4 by decide]
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 5 m] at hz ⊢
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hz, map_zero, map_zero]
  have ho := forget_old L stable.option none (center_section L)
  have hz : π₂ 1 = 0 :=
    U.push_eq_zero_of_degree_zero 1 _ stable.option _ SetLike.GradedOne.one_mem
  have hz₁ : π₁ 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ stable _ SetLike.GradedOne.one_mem
  have hk : κ * κ = 3 * ψ 0 ^ 2 := (pow_two _).symm.trans (kappa_square L)
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add,
      center_new L] <;>
    simp only [↓push_flag L detect, pow_zero, mul_one, ho, hz, hz₁, map_zero, hk] <;> ring


-- Group the two truncated geometric series by total power. Terms above
-- dimension vanish as classes before either pushforward.
omit L detect in
private theorem poles {S : Type} [Fintype S] (P : PsiClasses C)
    (h : StableArity 1 S) (l m : S) (w : Coefficientˣ) :
    flag P h l w * flag P h m w =
      ∑ n ∈ Finset.range (StableArity.dimension 1 S + 1), ((w : Coefficient)⁻¹ ^ (n+2)) •
        ∑ i ∈ Finset.range (n+1), P.psi 1 _ h l ^ i * P.psi 1 _ h m ^ (n-i) := by
  let u := (w : Coefficient)⁻¹
  let d := StableArity.dimension 1 S
  let box := Finset.range (d+1) ×ˢ Finset.range (d+1)
  let tri := box.filter (fun p ↦ p.1+p.2 ≤ d)
  let f (p : ℕ × ℕ) := (u^(p.2+1) * u^(p.1+1)) •
    (P.psi 1 _ h l ^ p.1 * P.psi 1 _ h m ^ p.2)
  have upper : ∑ p ∈ tri, f p = ∑ p ∈ box, f p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp ht
    have hd : d < p.1+p.2 := lt_of_not_ge fun hle ↦ ht (Finset.mem_filter.mpr ⟨hp, hle⟩)
    dsimp only [f]
    rw [past_dimension P h l m _ _ hd, smul_zero]
  have maps (p : ℕ × ℕ) (hp : p ∈ tri) : p.1+p.2 ∈ Finset.range (d+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
  have hx : flag P h l w * flag P h m w = ∑ p ∈ box, f p := by
    rw [flag, flag, Finset.sum_mul]
    simp only [Finset.mul_sum, Units.val_inv_eq_inv_val, smul_mul_assoc, mul_smul_comm,
      smul_smul, box, Finset.sum_product, f, d, u]
  rw [hx, ← upper, ← Finset.sum_fiberwise_of_maps_to maps f]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n < d+1 := Finset.mem_range.mp hn
  have layer : tri.filter (fun p ↦ p.1+p.2 = n) = Finset.HasAntidiagonal.antidiagonal n := by
    ext p
    simp only [tri, box, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [layer, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  dsimp only [f]
  rw [← pow_add, show n-i+1+(i+1) = n+2 by omega]

/-- One pole on a forgotten flag, before inserting the Hodge numerator. -/
theorem flag_eq (w : Coefficientˣ) :
    π₁ (flag P stable.option none w) =
      (2 * (w : Coefficient)⁻¹ ^ 2) • 1 +
        (w : Coefficient)⁻¹ ^ 3 • κ + (w : Coefficient)⁻¹ ^ 4 • ψ 0 ^ 2 := by
  rw [flag, show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
  simp only [map_sum, map_smul, push_flag L detect]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Units.val_inv_eq_inv_val, smul_zero]
  rw [mul_smul, two_smul, ← smul_add]
  simp only [one_add_one_eq_two, Nat.reduceAdd]

/-- Two equal poles, with only the auxiliary flag forgotten. -/
theorem retained_eq (l : Fin 2) (w : Coefficientˣ) :
    π₁ (flag P stable.option (some l) w * flag P stable.option none w) =
      (3 * (w : Coefficient)⁻¹ ^ 3) • 1 + (w : Coefficient)⁻¹ ^ 4 • (3 * ψ l + κ) +
        (6 * (w : Coefficient)⁻¹ ^ 5) • ψ 0 ^ 2 := by
  rw [poles, show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
  simp only [map_sum, map_smul, push_retained L detect]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Algebra.smul_def, map_mul, map_ofNat]
  ring

/-- Two equal poles pushed from the four-marked elliptic center. -/
theorem center_eq (w : Coefficientˣ) :
    π₁ (π₂ (flag P stable.option.option (some none) w * flag P stable.option.option none w)) =
      (10 * (w : Coefficient)⁻¹ ^ 4) • 1 + (8 * (w : Coefficient)⁻¹ ^ 5) • κ +
        (12 * (w : Coefficient)⁻¹ ^ 6) • ψ 0 ^ 2 := by
  rw [poles, show StableArity.dimension 1 (Option (Option (Fin 2))) = 4 by decide]
  simp only [map_sum, map_smul, push_center L detect]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Algebra.smul_def, map_mul, map_ofNat]
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

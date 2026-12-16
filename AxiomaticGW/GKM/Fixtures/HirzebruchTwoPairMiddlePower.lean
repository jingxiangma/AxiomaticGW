/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddleSeries

/-! # Marked cotangent powers on the rational four-point sources at 2E

Both original marks persist through the ordered nonseparating pushforward.
In the separating chain the rational center loses the distal flag first.
The target cotangent then vanishes on the rational three-point component,
whereas the first source cotangent integrates to one on the forgotten fiber.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable rationalTail_eq)
open EllipticPairVolumes (ellipticBoundary Geometry)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable labels)
open StableArity (zero_option_fin_two)
open StableBridgeLocalization (flag)
open scoped TensorProduct

local notation "cut" => StableArity.double_option_iff.mpr stable
local notation "three" => zero_option_fin_two

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "M" => C.H 0 (Option (Option (Fin 2)))
local notation "Y" => C.H 1 (Fin 2)

/-- Monomial at the two original marks, leaving both branches at power zero. -/
def fourPower (d : Fin 2 → ℕ) : M :=
  P.monomial 0 _ cut (PsiClasses.nonseparatingPowers d)

private theorem fourPower_zero : fourPower P 0 = 1 := by
  rw [fourPower, PsiClasses.nonseparatingPowers_zero, Pi.zero_def, P.monomial_zero]

private theorem fourPower_increase (i : Fin 2) (d : Fin 2 → ℕ) :
    fourPower P (d + Pi.single i 1) =
      fourPower P d * P.psi 0 _ cut (some (some i)) := by
  rw [fourPower, fourPower, ← P.nonseparating_monomial 0 _ stable,
    ← P.nonseparating_monomial 0 _ stable, P.monomial_add, P.monomial_single,
    pow_one, map_mul, P.nonseparating_psi]

private theorem past_top (d : Fin 2 → ℕ) (hd : d ≠ 0) (u : M)
    (hu : u ∈ (M).degree 1) : fourPower P d * u = 0 := by
  apply C.eq_zero_of_dimension_lt 0 _ cut _ _
    (SetLike.mul_mem_graded (P.monomial_degree _ _ _ _) hu)
  rw [show StableArity.dimension 0 (Option (Option (Fin 2))) = 1 by decide]
  apply Nat.succ_lt_succ
  apply Nat.pos_of_ne_zero
  intro h
  apply hd
  funext i
  exact Finset.sum_eq_zero_iff.mp h (some (some i)) (Finset.mem_univ _)

/-- An ordered smoothing term at the four-valent vertex in slot 18. -/
def cyclePowerTerm (b : List ℕ) (d : Fin 2 → ℕ) : Y :=
  N.push 0 _ stable (fourPower P d *
    (P.psi 0 _ cut none ^ b[0]! * P.psi 0 _ cut (some none) ^ b[1]!))

/-- Slot 18 with both old markings on the same rational component. -/
def cyclePower (z : Coefficientˣ) (d : Fin 2 → ℕ) : Y :=
  N.push 0 _ stable (fourPower P d * fourFlags P z)

/-- Slot 19, where each component of the ordered split point carries one marking. -/
def pointPower (d : Fin 2 → ℕ) : Y :=
  N.push 0 _ stable (fourPower P d * splitPoint F)

/-- Removing the old powers leaves the ordered cycle monomial. -/
theorem cyclePowerTerm_zero (b : List ℕ) :
    cyclePowerTerm N P b 0 = N.push 0 _ stable
      (P.psi 0 _ cut none ^ b[0]! * P.psi 0 _ cut (some none) ^ b[1]!) := by
  rw [cyclePowerTerm, fourPower_zero, one_mul]

/-- The primary cycle retains both smoothing poles. -/
theorem cyclePower_zero (z : Coefficientˣ) :
    cyclePower N P z 0 = N.push 0 _ stable (fourFlags P z) := by
  rw [cyclePower, fourPower_zero, one_mul]

/-- The primary split cycle is the ordered two-node point. -/
theorem pointPower_zero :
    pointPower F N P 0 = N.push 0 _ stable (splitPoint F) := by
  rw [pointPower, fourPower_zero, one_mul]

/-- Any positive old power kills the split point already on the four-point curve. -/
theorem pointPower_of_ne (d : Fin 2 → ℕ) (hd : d ≠ 0) : pointPower F N P d = 0 := by
  have hs : splitPoint F ∈ (M).degree 1 := by
    apply C.rename_degree
    apply C.rename_degree
    exact F.push_degree 0 0 _ _ three three 0 _
      (tmul_mem_tensorDegree _ _ (i := 0) (j := 0) SetLike.GradedOne.one_mem
        SetLike.GradedOne.one_mem)
  rw [pointPower, past_top P d hd _ hs, map_zero]

private theorem cycle_step (u : M) (i : Fin 2) (d : Fin 2 → ℕ) :
    N.push 0 _ stable (fourPower P (d + Pi.single i 1) * u) -
      N.push 0 _ stable (fourPower P d * u) * P.psi 1 _ stable i = 0 := by
  rw [fourPower_increase, mul_comm _ (P.psi 0 _ cut _), mul_assoc,
    ← P.nonseparating_psi 0 _ stable, N.projection_formula, mul_comm, sub_self]

/-- Either old cotangent passes through the gluing of the ordered loop. -/
theorem cyclePower_step (z : Coefficientˣ) (i : Fin 2) (d : Fin 2 → ℕ) :
    cyclePower N P z (d + Pi.single i 1) - cyclePower N P z d * P.psi 1 _ stable i = 0 :=
  cycle_step N P (fourFlags P z) i d

/-- The same gluing identity holds on the split point. -/
theorem pointPower_step (i : Fin 2) (d : Fin 2 → ℕ) :
    pointPower F N P (d + Pi.single i 1) - pointPower F N P d * P.psi 1 _ stable i = 0 :=
  cycle_step N P (splitPoint F) i d

/-- Sum the ordered cycle monomials with the two original powers fixed. -/
theorem cyclePower_series (z : Coefficientˣ) (d : Fin 2 → ℕ) :
    ((localPowers 0 2 2).map fun b ↦
      (1 / (z : Coefficient)^(b.2.sum + 2)) • cyclePowerTerm N P b.2 d).sum =
      cyclePower N P z d := by
  rw [cyclePower, ← four_series P z, ← List.sum_map_mul_left]
  simp only [List.map_map, Function.comp_def,
    mul_smul_comm, map_list_sum, map_smul, cyclePowerTerm]

/-- Slot 8 with prescribed elliptic and rational powers before forgetting the distal flag. -/
def middlePowerTerm (a : ℕ × List ℕ) (b : List ℕ) (d : Fin 2 → ℕ) : Y :=
  C.rename 1 _ _ (handleStable.separating three) stable
    (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
    (F.push 1 0 _ _ handleStable three
      ((ellipticBoundary N handleStable ^ a.1 * P.psi 1 _ handleStable none ^ a.2[0]!)
        ⊗ₜ[Coefficient] U.push 0 _ three
          (fourPower P d * (P.psi 0 _ cut none ^ b[0]! * P.psi 0 _ cut (some none) ^ b[1]!))))

/-- Slot 8 with both old powers on the rational middle vertex before stabilization. -/
def middlePower (H : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) : Y :=
  C.rename 1 _ _ (handleStable.separating three) stable
    (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
    (F.push 1 0 _ _ handleStable three
      (((1 - H • ellipticBoundary N handleStable) * flag P handleStable none z)
        ⊗ₜ[Coefficient] U.push 0 _ three (fourPower P d * fourFlags P (-z))))

/-- Removing the old powers recovers the original chain monomial. -/
theorem middlePowerTerm_zero (a : ℕ × List ℕ) (b : List ℕ) :
    middlePowerTerm U F N P a b 0 = middleTerm U F N P a b := by
  rw [middlePowerTerm, fourPower_zero, one_mul, middleTerm]

/-- The primary middle vertex has exactly its two smoothing factors. -/
theorem middlePower_zero (H : Coefficient) (z : Coefficientˣ) :
    middlePower U F N P H z 0 = middle U F N P H z := by
  rw [middlePower, fourPower_zero, one_mul, middle]

/-- Sum the middle monomials in the archive order, with the rational list outermost. -/
theorem middlePower_series (H : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) :
    ((localPowers 0 2 2).flatMap fun b ↦ (localPowers 1 1 0).map fun a ↦
      ((-H)^a.1 / (z : Coefficient)^(a.2.sum + 1) *
        (1 / (-(z : Coefficient))^(b.2.sum + 2))) • middlePowerTerm U F N P a b.2 d).sum =
      middlePower U F N P H z d := by
  rw [middlePower, ← single_series N P handleStable none 0 (by decide), ← four_series P,
    ← List.sum_map_mul_left,
    show localPowers 0 2 2 = [(0, [0, 0]), (0, [0, 1]), (0, [1, 0])] by decide,
    show localPowers 1 1 0 = [(0, [0]), (0, [1]), (1, [0])] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    mul_smul_comm, map_add, map_smul, TensorProduct.tmul_add]
  simp only [middlePowerTerm, TensorProduct.add_tmul, TensorProduct.smul_tmul_smul,
    map_add, map_smul, Units.val_neg, add_assoc]

/-- Both target cotangents restrict to the trivalent rational factor. -/
theorem middlePower_psi (H : Coefficient) (z : Coefficientˣ) (i : Fin 2) (d : Fin 2 → ℕ) :
    middlePower U F N P H z d * P.psi 1 _ stable i = 0 := by
  let e : Fin 0 ⊕ Fin 2 ≃ Fin 2 := finSumFinEquiv
  have hr := P.rename_psi 1 _ _ (handleStable.separating three) stable e (.inr i)
  rw [show e (.inr i) = i by fin_cases i <;> rfl] at hr
  have hz := StableBridgeLocalization.psi_pow_zero P three (some i) 1 (by decide)
  rw [pow_one] at hz
  rw [middlePower, ← hr, ← map_mul, mul_comm, ← F.projection_formula 1 0,
    P.separating_psi_right, hz, TensorProduct.tmul_zero, zero_mul, map_zero, map_zero]

variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : Geometry G.forget G.sep G.irr G.psi)

include L

private theorem forget_point :
    G.forget.push 0 _ three (splitPoint G.sep) = 1 := by
  have h := forget_fourFlags G L 1
  rw [fourFlags_eq, map_add, map_smul, map_smul, G.forget.push_eq_zero_of_degree_zero
    0 _ three 1 SetLike.GradedOne.one_mem, smul_zero, zero_add] at h
  exact (smul_right_inj (show (2 : Coefficient) / ((↑(1 : Coefficientˣ) : Coefficient)^3) ≠ 0
    by norm_num)).mp h

private theorem forget_increase (z : Coefficientˣ) (i : Fin 2) (d : Fin 2 → ℕ) :
    G.forget.push 0 _ three
      (fourPower G.psi (d + Pi.single i 1) * fourFlags G.psi z) =
      if d = 0 then (1 / (z : Coefficient)^2) • (1 : C.H 0 (Option (Fin 2))) else 0 := by
  have hi : G.psi.psi 0 _ cut (some (some i)) = splitPoint G.sep := by
    rw [splitPoint, ← FourPointDivisors.kappa_eq_boundary L.Q G.irr G.psi L.K L.hK L.T 1,
      FourPointDivisors.kappa_eq_psi L.Q G.irr G.psi L.K L.hK L.T
        (labels.symm (some (some i))), G.psi.rename_psi, labels.apply_symm_apply]
  have hp := G.psi.psi_degree 0 _ cut (some (some i))
  rw [hi] at hp
  have sq : splitPoint G.sep * splitPoint G.sep = 0 :=
    C.eq_zero_of_dimension_lt 0 _ cut _ _ (SetLike.mul_mem_graded hp hp) (by decide)
  rw [fourPower_increase, hi, fourFlags_eq, mul_assoc, mul_add, mul_smul_comm, mul_smul_comm,
    mul_one, sq, smul_zero, add_zero, mul_smul_comm, map_smul]
  by_cases hd : d = 0
  · rw [if_pos hd, hd, fourPower_zero, one_mul, forget_point G L]
  rw [if_neg hd, past_top G.psi d hd _ hp, map_zero, smul_zero]

/-- Only an initial increment contributes to the difference. Its source cotangent
uses the full rational dimension, leaving only the two constant flag coefficients. -/
theorem middlePower_step (H : Coefficient) (z : Coefficientˣ) (i : Fin 2) (d : Fin 2 → ℕ) :
    middlePower G.forget G.sep G.irr G.psi H z (d + Pi.single i 1) -
      middlePower G.forget G.sep G.irr G.psi H z d * G.psi.psi 1 _ stable i =
    if d = 0 then (1 / (-(z : Coefficient))^2) • tail G.sep G.irr G.psi H z else 0 := by
  rw [middlePower_psi, sub_zero, middlePower, forget_increase G L]
  by_cases hd : d = 0
  · rw [if_pos hd, if_pos hd, TensorProduct.tmul_smul, map_smul, map_smul]
    simp only [tail, attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, rationalTail_eq, and_self, if_true, Units.val_neg]
  rw [if_neg hd, if_neg hd, TensorProduct.tmul_zero, map_zero, map_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailTrace
import AxiomaticGW.GKM.UnstableTailLocalization

/-! # The rational-tail part of the two-marked elliptic fan

Test the stabilized fan by a linear map killing the unit, the elliptic
Hodge line and degree two. Each leg or forgotten cotangent gives the same
image as the rational tail. The four placements on each oriented wall
then assemble into a product of restriction differences.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTailFan

open EquivariantCoefficients EllipticPairHodge EllipticPairCalibration
open EllipticPairStabilization (stable rationalTail_eq)
open EllipticPairVolumes (Geometry ellipticBoundary boundary_degree)
open EllipticPairPrimaryTop (kappa_zero)
open HodgeCohFT (HodgeChernPolynomial)
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open StableBridgeLocalization (flag)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    {M : Type*} [AddCommGroup M] [Module Coefficient M]
    (T : C.H 1 (Fin 2) →ₗ[Coefficient] M) (x : M)
    (h₁ : T 1 = 0) (hl : T (ellipticBoundary N stable) = 0)
    (h₂ : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, T z = 0)
    (hψ : ∀ i, T (P.psi 1 _ stable i) = x)
    (hκ : T (P.kappa U 1 _ stable 1) = x)
    (hδ : T (attach F P 0 0 1) = x)

include h₂ in
private theorem attached_divisor (z : C.H 1 (Option (Fin 0)))
    (hz : z ∈ (C.H 1 (Option (Fin 0))).degree 1) :
    T (attach F P 0 0 z) = 0 := by
  apply h₂
  simp only [attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, rationalTail_eq, and_self, if_true]
  apply C.rename_degree
  exact F.push_degree 1 0 _ _ handleStable _ 1 _
    (tmul_mem_tensorDegree _ _ (j := 0) hz SetLike.GradedOne.one_mem)

include L hL h₂

include hδ in
private theorem attached (p : Index X) (w : Coefficientˣ) :
    T (attach F P 0 0 (projector X H p handleStable * flag P handleStable none w)) =
      ((request X).euler p * (w : Coefficient)⁻¹) • x := by
  have hp := P.psi_degree 1 _ handleStable none
  have hlψ := C.eq_zero_of_dimension_lt 1 _ handleStable _ _
    (SetLike.mul_mem_graded (boundary_degree N handleStable) hp) (by decide)
  rw [projector, EllipticPairProjector.numerator X L H hL, flag,
    show StableArity.dimension 1 (Option (Fin 0)) = 1 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val, sub_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm,
    mul_one, hlψ, map_sub, map_add, map_smul, smul_zero, add_zero, sub_zero,
    attached_divisor F P T h₂ _ hp, attached_divisor F P T h₂ _ (boundary_degree N handleStable),
    hδ, smul_smul]
  rw [mul_comm]

include h₁ hl in
private theorem linear (p : Index X) (a b c : Coefficient) (z y : C.H 1 (Fin 2))
    (hz : z ∈ (C.H 1 (Fin 2)).degree 1) (hy : y ∈ (C.H 1 (Fin 2)).degree 2) :
    T (projector X H p stable * (a • 1 + b • z + c • y)) =
      ((request X).euler p * b) • T z := by
  have hlz := h₂ _ (SetLike.mul_mem_graded (boundary_degree N stable) hz)
  have hly := C.eq_zero_of_dimension_lt 1 _ stable _ _
    (SetLike.mul_mem_graded (boundary_degree N stable) hy) (by decide)
  rw [projector, EllipticPairProjector.numerator X L H hL]
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_one, hly,
    map_sub, map_add, map_smul, h₁, hl, hlz, h₂ _ hy, smul_zero, zero_add,
    add_zero, sub_zero, smul_smul]
  rw [mul_comm]

include h₁ hl

include hψ in
private theorem split_flag (p : Index X) (i : Fin 2) (w : Coefficientˣ) :
    T (projector X H p stable * flag P stable i w) =
      ((request X).euler p * (w : Coefficient)⁻¹ ^ 2) • x := by
  have hi := P.psi_degree 1 _ stable i
  have hi₂ : P.psi 1 _ stable i ^ 2 ∈ (C.H 1 (Fin 2)).degree 2 := by
    rw [pow_two]
    exact SetLike.mul_mem_graded hi hi
  rw [flag, show StableArity.dimension 1 (Fin 2) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val, linear X U F N P H L hL T h₁ hl h₂ p _ _ _ _ _ hi hi₂, hψ]

include hκ in
private theorem forgotten_flag (p : Index X) (w : Coefficientˣ) :
    T (projector X H p stable * U.push 1 _ stable (flag P stable.option none w)) =
      ((request X).euler p * (w : Coefficient)⁻¹ ^ 3) • x := by
  have double (a : Coefficient) : a • (2 : C.H 1 (Fin 2)) = (2 * a) • 1 := by
    rw [mul_smul, two_smul, ← smul_add, one_add_one_eq_two]
  rw [UnstableTailLocalization.push_flag,
    show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val,
    kappa_zero U F N P L, double, linear X U F N P H L hL T h₁ hl h₂ p _ _ _ _ _
      (P.kappa_degree U 1 _ stable 1) (P.kappa_degree U 1 _ stable 2), hκ]

include hψ hκ hδ

private theorem wall (p : Index X) (w : Coefficientˣ) (E A A' B B' : Coefficient) :
    T (wallSum U F P (projector X H p stable)
      (projector X H p handleStable * flag P handleStable none w) w E A A' B B' 0 0) =
      (-E * (request X).euler p / (w : Coefficient) ^ 2 * ((A - A') * (B - B'))) • x := by
  have h00 : (![0,0] : Fin 2 → ℕ) = (fun _ ↦ 0) := by funext t; fin_cases t <;> rfl
  have hold : (fun m : Option (Fin 2) ↦ m.elim 0 (fun _ ↦ (0 : ℕ))) = fun _ ↦ 0 := by
    funext m
    cases m <;> rfl
  simp only [wallSum, pow_zero, mul_one, h00, EllipticPairForget.retained, hold, P.monomial_zero,
    one_mul, U.projection_formula, map_add, map_smul, attached X U F N P H L hL T x h₂ hδ,
    split_flag X U F N P H L hL T x h₁ hl h₂ hψ, forgotten_flag X U F N P H L hL T x h₁ hl h₂ hκ,
    smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- Every orientation contributes the product of its two endpoint differences
times the tested tail. The Euler factor refers to the elliptic endpoint. -/
theorem apply_classValue (d : Direction X) (j l : Index X) :
    T (classValue X U F P H d j l 0 0) =
      ((orientations X d).map (EllipticPairTailTrace.wall X d
        ((request X).restrictions.col j) ((request X).restrictions.col l))).sum • x := by
  rw [regroup]
  induction orientations X d with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, map_zero, zero_smul]
  | cons z zs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add, ih, add_smul]
    unfold oriented
    dsimp only
    rw [P.monomial_zero, one_mul, wall X U F N P H L hL T x h₁ hl h₂ hψ hκ hδ]
    rfl

end AxiomaticGW.GKM.EllipticPairTailFan

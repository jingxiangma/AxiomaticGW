/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearTrace
import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
import AxiomaticGW.GKM.UnstableTailLocalization

/-! # Testing the primitive elliptic fan against a single cotangent

The linear smoothing term pairs with the labelled cotangent, while the
constant term pairs with the Hodge correction in the projector. When both
labels stay on the elliptic component, forgetting the flag doubles these
two contributions and shifts the smoothing power by one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairPrimaryDivisor

open EquivariantCoefficients EllipticPairHodge EllipticPairCalibration
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary boundary_degree)
open EllipticPairClassicalComparison (pair ordered_loop)
open EllipticPairPrimaryTop (kappa_zero)
open EllipticPairDivisorGeometry (kappa_mul_psi)
open HodgeCohFT (HodgeChernPolynomial)
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open StableBridgeLocalization (flag)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

include L hL

private theorem linear_moment (p : Index X) (i : Fin 2)
    (a b c : Coefficient) (x y : C.H 1 (Fin 2))
    (hx : x ∈ (C.H 1 (Fin 2)).degree 1) (hy : y ∈ (C.H 1 (Fin 2)).degree 2) :
    I.integrate 1 _ stable
      (projector X H p stable * (a • 1 + b • x + c • y) * P.psi 1 _ stable i) =
      (request X).euler p * b * I.integrate 1 _ stable (x * P.psi 1 _ stable i) -
        (request X).tangentSum p * a / 24 := by
  have hi := P.psi_degree 1 _ stable i
  have hxy := C.eq_zero_of_dimension_lt 1 _ stable _ _ (SetLike.mul_mem_graded hy hi)
    (by decide)
  have hboundary := C.eq_zero_of_dimension_lt 1 _ stable _ _
    (SetLike.mul_mem_graded (boundary_degree N stable) (SetLike.mul_mem_graded hx hi))
    (by decide)
  have hψ := I.integrate_of_degree_ne 1 _ stable _ _ hi (by decide)
  have hvol : I.integrate 1 _ stable (ellipticBoundary N stable * P.psi 1 _ stable i) =
      1 / 24 := by
    rw [ellipticBoundary, smul_mul_assoc, map_smul, ordered_loop L i, smul_eq_mul, mul_one]
  rw [mul_assoc, projector, EllipticPairProjector.numerator X L H hL]
  simp only [add_mul, smul_mul_assoc, one_mul, hxy, smul_zero, add_zero, sub_mul, mul_add,
    mul_smul_comm, hboundary]
  simp only [map_sub, map_add, map_smul, map_zero, hψ, hvol, smul_eq_mul, mul_zero]
  ring

private theorem flag_moment (p : Index X) (i j : Fin 2) (w : Coefficientˣ) :
    I.integrate 1 _ stable
      (projector X H p stable * flag P stable j w * P.psi 1 _ stable i) =
      ((request X).euler p / (w : Coefficient)^2 -
        (request X).tangentSum p / (w : Coefficient)) / 24 := by
  have hj := P.psi_degree 1 _ stable j
  have hj₂ : P.psi 1 _ stable j ^ 2 ∈ (C.H 1 (Fin 2)).degree 2 := by
    rw [pow_two]
    exact SetLike.mul_mem_graded hj hj
  rw [flag, show StableArity.dimension 1 (Fin 2) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Units.val_inv_eq_inv_val, linear_moment X U F N P H L hL p i _ _ _ _ _ hj hj₂, pair L i j]
  ring

private theorem push_moment (p : Index X) (i : Fin 2) (w : Coefficientˣ) :
    I.integrate 1 _ stable
      (projector X H p stable * U.push 1 _ stable (flag P stable.option none w) *
        P.psi 1 _ stable i) =
      2 * ((request X).euler p / (w : Coefficient)^2 -
        (request X).tangentSum p / (w : Coefficient)) / (w : Coefficient) / 24 := by
  have h₂ (a : Coefficient) : a • (2 : C.H 1 (Fin 2)) = (2 * a) • 1 := by
    rw [mul_smul, two_smul, ← smul_add, one_add_one_eq_two]
  rw [UnstableTailLocalization.push_flag,
    show StableArity.dimension 1 (Option (Fin 2)) = 3 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Units.val_inv_eq_inv_val, kappa_zero U F N P L, h₂, linear_moment X U F N P H L hL p i
      _ _ _ _ _ (P.kappa_degree U 1 _ stable 1) (P.kappa_degree U 1 _ stable 2),
    kappa_mul_psi U F N P L]
  ring


private theorem wall_moment (i : Fin 2) (p : Index X) (x : C.H 1 (Option (Fin 0)))
    (w : Coefficientˣ) (E A A' B B' : Coefficient) :
    I.integrate 1 _ stable
      (wallSum U F P (projector X H p stable) x w E A A' B B' 0 0 * P.psi 1 _ stable i) =
      E * ((request X).euler p / (w : Coefficient)^2 -
        (request X).tangentSum p / (w : Coefficient)) *
        ((A' - A) * B + (B' - B) * A) / 24 := by
  have h00 : (![0,0] : Fin 2 → ℕ) = (fun _ ↦ 0) := by funext t; fin_cases t <;> rfl
  have hold : (fun m : Option (Fin 2) ↦ m.elim 0 (fun _ ↦ (0 : ℕ))) = fun _ ↦ 0 := by
    funext m
    cases m <;> rfl
  simp only [wallSum, add_mul, attach_mul_psi, zero_add, pow_zero, mul_one, h00,
    EllipticPairForget.retained, hold, P.monomial_zero, one_mul, U.projection_formula,
    smul_mul_assoc]
  simp only [map_add, map_smul, flag_moment X U F N P H L hL,
    push_moment X U F N P H L hL, smul_eq_mul]
  field_simp
  ring

/-- The primitive primary tested against the cotangent at either labelled mark.
The signed outgoing flag varies with orientation, while the edge weight is fixed. -/
theorem integral (d : Direction X) (j l : Index X) (i : Fin 2) :
    I.integrate 1 _ stable (classValue X U F P H d j l 0 0 * P.psi 1 _ stable i) =
      ((orientations X d).map (EllipticPairLinearTrace.wall X d
        ((request X).restrictions.col j) ((request X).restrictions.col l))).sum := by
  rw [regroup]
  induction orientations X d with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, zero_mul, map_zero]
  | cons z zs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul, map_add, ih]
    unfold oriented
    dsimp only
    rw [wall_moment X U F N P H L hL i]
    rfl

end AxiomaticGW.GKM.EllipticPairPrimaryDivisor

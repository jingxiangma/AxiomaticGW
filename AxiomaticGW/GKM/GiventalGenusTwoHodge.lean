/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingGeometry
public import AxiomaticGW.GKM.HodgeCohFT

/-! # The first Hodge class on both unmarked genus-two boundaries

The separating pullback is the linear coefficient of the product of two
elliptic Chern polynomials. The handle pullback is the elliptic Hodge line
with both ordered flags retained.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHodge

open GiventalGenusTwoSeparating HodgeCohFT
open GenusOnePsi (stableArity)
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoHandle (stable)
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} {Z : StrataRealization C 2 (Fin 0)}
    (H : HodgeChernPolynomial C)
    (A : GiventalGenusTwoHandleMoments.Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (B : GiventalGenusTwoBoundary.Picard Z)
    (hB : B.hodge = (H.total 2 _ (stable (Fin 0))).coeff 1)

local notation "t" => handleStable
local notation "s" => stable (Fin 0)
local notation "ξ" => P.psi 1 (Option (Fin 0)) handleStable none
local notation "u" => (1 : C.H 1 (Option (Fin 0)))

include hL hB A in
/-- Both normalizations of the Picard Hodge class follow from the supplied
Chern polynomial and the cotangent identification on the one-pointed
elliptic curve. The handle has one normalized ordered loop. -/
theorem restrictions : pull C B.hodge = ξ ⊗ₜ[K] u + u ⊗ₜ[K] ξ ∧
    C.nonseparating 1 (Fin 0) s B.hodge = GiventalGenusTwoHandleMoments.line N := by
  have he : (H.total 1 _ t).coeff 1 = ξ := by
    rw [← H.rename 1 _ _ stableArity t (finSuccEquiv 0), Polynomial.coeff_map, hL]
    exact (P.rename_psi 1 _ _ stableArity t (finSuccEquiv 0) 0).trans
      (by rw [finSuccEquiv_zero])
  rw [hB]
  constructor
  · let e := (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0).symm
    have hr := congrArg (fun f ↦ Polynomial.coeff f 1)
      (H.rename 2 _ _ s (handleStable.separating t) e)
    rw [Polynomial.coeff_map] at hr
    change C.separating 1 1 _ _ t t ((C.rename 2 _ _ s _ e).toAlgHom.toRingHom _) = _
    rw [hr]
    change (C.separating 1 1 _ _ t t).toRingHom _ = _
    rw [← Polynomial.coeff_map, H.separating 1 1 _ _ t t, Polynomial.coeff_mul,
      show Finset.antidiagonal (1 : ℕ) = {(1, 0), (0, 1)} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Polynomial.coeff_map, he, H.constant, map_one, one_mul, mul_one,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
  · change (C.nonseparating 1 _ s).toRingHom _ = _
    rw [← Polynomial.coeff_map, H.nonseparating 1 _ s, ← H.forget 1 _ t,
      Polynomial.coeff_map, he]
    change C.forget 1 _ t ξ = _
    rw [PsiBoundaryExpansion.forget_psi_eq F N P A.psiForget A.tail t none,
      GiventalGenusTwoHandleMoments.flag_psi A, GiventalGenusTwoHandleMoments.tail,
      add_sub_cancel_right]

end AxiomaticGW.GKM.GiventalGenusTwoHodge

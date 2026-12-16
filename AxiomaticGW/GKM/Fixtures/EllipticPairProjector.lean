/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairVolumes
public import AxiomaticGW.GKM.Fixtures.EllipticCoverHodge

/-! # The elliptic projector at arbitrary stable arity

The one-marked Hodge identification extends to every positive number of
markings because the tangent twist and ordered loop both pull back under
forgetting and respect relabelling. Multiplication by the fixed-point Euler
character then recovers the numerator used at an elliptic localization vertex.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairProjector
open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairVolumes HodgeCohFT SurfaceHodgeCohFT EllipticClassicalDiagonal
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}

private theorem pullback (G : GluingForgetfulCompatibility F N)
    (M : DiagonalCohFT.MultiplicativeClass C) (a : Coefficient)
    (base : M.value 1 (Fin 1) stableArity = 1 - a • ellipticBoundary N stableArity)
    {S : Type} [Fintype S] (s : StableArity 1 S) :
    M.value 1 S s = 1 - a • ellipticBoundary N s := by
  let st (n : ℕ) : StableArity 1 (Fin (n+1)) := by
    simp only [StableArity, Fintype.card_fin]
    omega
  have ordered (n : ℕ) :
      M.value 1 _ (st n) = 1 - a • ellipticBoundary N (st n) := by
    induction n with
    | zero => exact base
    | succ n ih =>
      apply (C.rename 1 _ _ (st (n+1)) (st n).option (finSuccEquiv (n+1))).injective
      rw [M.rename, ← M.forget 1 _ (st n), ih, map_sub, map_one, map_smul,
        EllipticPairVolumes.forget F N G, map_sub, map_one, map_smul, EllipticPairVolumes.rename]
  let n := Fintype.card S - 1
  let e : Fin (n+1) ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    unfold StableArity at s
    dsimp only [n]
    omega)
  rw [← M.rename 1 _ _ (st n) s e, ordered, map_sub, map_one, map_smul, EllipticPairVolumes.rename]

/-- The Euler-scaled value of the surface Hodge CohFT at a repeated projector
is the elliptic numerator `uv − (u+v)λ₁` with the signed tangent characters. -/
theorem numerator (L : Geometry U F N P) (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (p : Index X) {S : Type} [Fintype S] [Nonempty S] (s : StableArity 1 S) :
    (request X).euler p • (SurfaceHodgeCohFT.theory X H).omega 1 S s (fun _ ↦ Pi.single p 1) =
      (request X).euler p • (1 : C.H 1 S) -
        (request X).tangentSum p • ellipticBoundary N s := by
  have base := EllipticCoverStabilization.tangent_twist P H hL (tangentUnit X p)
  rw [L.hp] at base
  have coeff : (request X).euler p * ((tangentUnit X p 0 : Coefficient)⁻¹ +
      (tangentUnit X p 1 : Coefficient)⁻¹) = (request X).tangentSum p := by
    simp only [tangentUnit, Units.val_mk0, (tangent_frame X p).1, (tangent_frame X p).2]
    rw [mul_add, mul_right_comm _ _ (tangent X p 0)⁻¹, mul_inv_cancel₀ (tangent_ne_zero X p 0),
      one_mul, mul_assoc, mul_inv_cancel₀ (tangent_ne_zero X p 1), mul_one, add_comm]
  rw [EllipticCoverHodge.projector, pullback L.G _ _ base s, smul_sub, smul_smul, coeff]

end AxiomaticGW.GKM.EllipticPairProjector

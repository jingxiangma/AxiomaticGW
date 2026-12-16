/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairCycle
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStar
import AxiomaticGW.GKM.Fixtures.EllipticPairTailGeometry

/-! # Stabilization with one elliptic smoothing flag at twice the exceptional curve

The elliptic end carries two, one or no original markings. With both
markings on the rational center of a chain one must first forget the
distal flag there. Its two tangent weights are opposite to the elliptic
one. Moving, deck and graph factors are external to these classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable rationalTail_eq)
open StableBridgeLocalization (flag)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "λ₁" => ellipticBoundary N stable

/-- Both labels are on the elliptic vertex, so its flag must be forgotten. -/
def both (h : Coefficient) (z : Coefficientˣ) : C.H 1 (Fin 2) :=
  U.push 1 _ stable ((1 - h • ellipticBoundary N stable.option) * flag P stable.option none z)

/-- The marking that lies away from the elliptic end replaces its flag. -/
def split (h : Coefficient) (z : Coefficientˣ) (i : Fin 2) : C.H 1 (Fin 2) :=
  (1 - h • λ₁) * flag P stable i z

/-- No original marking on the elliptic end. The stabilized rational
component carries its two original markings and the attaching point. -/
def tail (h : Coefficient) (z : Coefficientˣ) : C.H 1 (Fin 2) :=
  attach F P 0 0 ((1 - h • ellipticBoundary N handleStable) * flag P handleStable none z)

/-- Both labels are on the rational middle vertex in slot eight. Its distal
flag disappears, while the other flag becomes the rational branch of the node. -/
def middle (h : Coefficient) (z : Coefficientˣ) : C.H 1 (Fin 2) :=
  C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
    (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
    (F.push 1 0 _ _ handleStable zero_option_fin_two
      (((1 - h • ellipticBoundary N handleStable) * flag P handleStable none z) ⊗ₜ[Coefficient]
        U.push 0 _ zero_option_fin_two (fourFlags P (-z))))

variable {U F N P} (L : Geometry U F N P)
    (detect : ∀ x ∈ (C.H 1 (Fin 2)).degree 2, I.integrate 1 _ stable x = 0 → x = 0)

section
variable (h : Coefficient) (z : Coefficientˣ)
local notation "u" => (z : Coefficient)⁻¹

include L detect in
/-- Forgetting the elliptic flag supplies κ₀, κ₁ and κ₂ before the Hodge correction. -/
theorem both_eq :
    both U N P h z = normal F N P (2*u^2) (2*u^3 - 2*h*u^2) (u^3) (u^4 - h*u^3) := by
  have hb : 1 - h • ellipticBoundary N stable.option =
      C.forget 1 _ stable (1 - h • λ₁) := by
    rw [map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  rw [both, hb, U.projection_formula, flag_eq L detect, EllipticPairTailGeometry.kappa U F N P L,
    smul_add, hodge_action L]
  congr 1
  ring

include L in
/-- Both ordered split placements yield the same four coordinates. -/
theorem split_eq (i : Fin 2) :
    split N P h z i = normal F N P u (u^2 - h*u) (u^2) (u^3 - h*u^2) := by
  have hh := hodge_action L h u 0 (u^2) (u^3)
  rw [zero_smul, zero_add, zero_add] at hh
  rw [split, flag, show StableArity.dimension 1 (Fin 2) = 2 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val,
    pow_zero, pow_one, psi_eq L i, Nat.reduceAdd]
  exact hh

include L detect in
/-- With a stable rational tail the elliptic flag gives the separating
divisor and the attached elliptic cotangent. -/
theorem tail_eq :
    tail F N P h z = normal F N P 0 0 u (u^2 - h*u) := by
  have hp : P.psi 1 _ handleStable none * P.psi 1 _ handleStable none = 0 := by
    rw [← pow_two]
    exact StableBridgeLocalization.psi_pow_zero P handleStable none 2 (by decide)
  rw [tail, handle_boundary L, flag, show StableArity.dimension 1 (Option (Fin 0)) = 1 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Units.val_inv_eq_inv_val,
    pow_zero, pow_one, sub_mul, one_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_one, hp,
    smul_zero, add_zero, map_sub, map_add, map_smul, attach_psi L detect, normal, zero_smul,
    sub_zero, smul_sub, smul_smul, Nat.reduceAdd, sub_smul]
  rw [mul_comm u h, sub_add_eq_add_sub, add_sub_assoc]

end

variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L₀ : Geometry G.forget G.sep G.irr G.psi)

include L₀ in
/-- The rational four-point contribution is the proper pushforward along its
forgotten flag, with the signed weight of the opposite endpoint. -/
theorem middle_eq (h : Coefficient) (z : Coefficientˣ) :
    middle G.forget G.sep G.irr G.psi h z =
      (2 / (-(z : Coefficient)) ^ 3) • tail G.sep G.irr G.psi h z := by
  rw [middle, forget_fourFlags G L₀, TensorProduct.tmul_smul, map_smul, map_smul]
  simp only [tail, attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, rationalTail_eq, and_self, if_true, Units.val_neg]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

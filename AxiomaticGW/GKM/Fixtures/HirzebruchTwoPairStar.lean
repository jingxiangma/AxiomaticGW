/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairNormal
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFlags
import AxiomaticGW.GKM.Fixtures.EllipticPairTailGeometry

/-! # Stabilized classes for a double exceptional chain with elliptic center

A leaf with one marking retains its incident flag as that label. A leaf
with both markings retains the separating node instead. Every other leaf
leaves a flag to forget. The Hodge numerator descends from the stabilized
elliptic component. All moving factors and symmetries remain external.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag psi_pow_zero)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "λ₁" => ellipticBoundary N stable
local notation "ψ" => P.psi 1 _ stable 0

/-- Slot 13. Both marks lie on the center and both flags are auxiliary. -/
def starCenter (h : Coefficient) (z : Coefficientˣ) : V :=
  U.push 1 _ stable (U.push 1 _ stable.option
    (C.forget 1 _ stable.option (C.forget 1 _ stable (1 - h • λ₁)) *
      (flag P stable.option.option (some none) z * flag P stable.option.option none z)))

/-- Slots 14 and 15. The label on a leaf replaces its flag. -/
def starRetained (h : Coefficient) (z : Coefficientˣ) (l : Fin 2) : V :=
  U.push 1 _ stable (C.forget 1 _ stable (1 - h • λ₁) *
    (flag P stable.option (some l) z * flag P stable.option none z))

/-- Slot 16. Forget the unmarked leaf, rename the remaining flag to the
node label and attach the three-pointed rational component. -/
def starTogether (h : Coefficient) (z : Coefficientˣ) : V :=
  attach F P 0 0 (C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)
    (U.push 1 _ stableArity
      (C.forget 1 _ stableArity (1 - h • ellipticBoundary N stableArity) *
        (flag P stableArity.option (some 0) z * flag P stableArity.option none z))))

/-- Slot 17. A mark on each leaf leaves two named cotangent flags. -/
def starDistinct (h : Coefficient) (z : Coefficientˣ) : V :=
  (1 - h • λ₁) * (flag P stable 0 z * flag P stable 1 z)

variable {U F N P} (L : Geometry U F N P)
    (detect : ∀ x ∈ (C.H 1 (Fin 2)).degree 2, I.integrate 1 _ stable x = 0 → x = 0)

include L

/-- Multiply by the Hodge numerator and express the cotangent coefficient
in the basis of the Hodge and separating divisors. -/
theorem hodge_action (h f g c d : Coefficient) :
    (1 - h • λ₁) * (f • (1 : V) + (g • λ₁ + c • ψ) + d • ψ ^ 2) =
      normal F N P f (g + c - h*f) c (d - h*c) := by
  have hll := EllipticPairVolumes.square_zero F N L.G stable
  rw [pow_two] at hll
  have htop : λ₁ * ψ ^ 2 = 0 :=
    C.eq_zero_of_dimension_lt 1 _ stable _ _
      (SetLike.mul_mem_graded (EllipticPairVolumes.boundary_degree N stable)
        (SetLike.pow_mem_graded 2 (P.psi_degree 1 _ stable 0))) (by decide)
  have ht : attach F P 0 0 1 = ψ - λ₁ := by
    rw [EllipticPairTailGeometry.psi U F N P L 0, add_sub_cancel_left]
  rw [sub_mul, one_mul, smul_mul_assoc, normal, ht]
  simp only [mul_add, mul_smul_comm, mul_one, hll, boundary_psi L, htop, smul_zero, zero_add,
    add_zero]
  simp only [Algebra.smul_def, map_mul, map_add, map_sub]
  ring

variable (h : Coefficient) (z : Coefficientˣ)
local notation "u" => (z : Coefficient)⁻¹

include detect in
/-- The unmarked leaves give the first two kappa classes and the correction
from the resolved forgetful square. -/
theorem starCenter_eq :
    starCenter U N P h z = normal F N P (10*u^4) (16*u^5 - 10*h*u^4)
      (8*u^5) (12*u^6 - 8*h*u^5) := by
  rw [starCenter, U.projection_formula, U.projection_formula, center_eq L detect,
    EllipticPairTailGeometry.kappa U F N P L, smul_add, hodge_action L]
  congr 1 <;> ring

include detect in
/-- The same coefficients apply whichever original mark is retained on a leaf. -/
theorem starRetained_eq (l : Fin 2) :
    starRetained U N P h z l = normal F N P (3*u^3) (5*u^4 - 3*h*u^3)
      (4*u^4) (6*u^5 - 4*h*u^4) := by
  have hκ : u^4 • (3 * P.psi 1 _ stable l + P.kappa U 1 _ stable 1) =
      u^4 • λ₁ + (4*u^4) • ψ := by
    rw [psi_eq L l, EllipticPairTailGeometry.kappa U F N P L]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  rw [starRetained, U.projection_formula, retained_eq L detect, hκ, hodge_action L]
  congr 1 <;> ring

include detect in
/-- Two marks on the same leaf yield the separating class and the attached
cotangent. There is no factor for exchanging the marked and unmarked leaf. -/
theorem starTogether_eq :
    starTogether U F N P h z = normal F N P 0 0 (2*u^3) (3*u^4 - 2*h*u^3) := by
  rw [starTogether, ← L.hp, ← markedLeaf, markedLeaf_eq U P L.laws,
    EllipticCoverStabilization.normal, map_add, map_smul, map_smul, map_one,
    P.rename_psi, finSuccEquiv_zero, map_add, map_smul, map_smul, attach_psi L detect,
    normal, zero_smul, zero_smul, zero_add, zero_add]

/-- For different leaves, multiply the two actual fixed-state flags directly
on the two-pointed curve, with no auxiliary marking. -/
theorem starDistinct_eq :
    starDistinct N P h z = normal F N P (u^2) (2*u^3 - h*u^2)
      (2*u^3) (3*u^4 - 2*h*u^3) := by
  have h3 : ψ ^ 3 = 0 := psi_pow_zero P stable 0 _ (by decide)
  have h4 : ψ ^ 4 = 0 := psi_pow_zero P stable 0 _ (by decide)
  have hprod : flag P stable 0 z * flag P stable 1 z =
      u^2 • (1 : V) + ((0 : Coefficient) • λ₁ + (2*u^3) • ψ) + (3*u^4) • ψ ^ 2 := by
    rw [flag, flag, show StableArity.dimension 1 (Fin 2) = 2 by decide]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Units.val_inv_eq_inv_val, psi_eq L 1, map_zero, Algebra.smul_def, map_pow,
      map_mul, map_ofNat]
    let c := algebraMap Coefficient (V).carrier u
    linear_combination 2*c^5*h3 + c^6*h4
  rw [starDistinct, hprod, hodge_action L]
  congr 1 <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge
import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison

/-! # Four coordinates for the two-marked elliptic localization sum

The ordered Hodge divisor and the separating tail are kept distinct.
Only top-degree classes are compared by integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
open EquivariantCoefficients
open EllipticPairStabilization (stable rationalTail_eq)
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}

section
variable (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- A linear combination of the unit, Hodge line, separating divisor and cotangent square. -/
def normal (a b c d : Coefficient) : C.H 1 (Fin 2) :=
  a • (1 : C.H 1 (Fin 2)) + b • ellipticBoundary N stable +
    c • attach F P 0 0 1 + d • P.psi 1 _ stable 0 ^ 2

/-- Add stabilized contributions coordinate by coordinate. -/
theorem normal_add (a b c d a' b' c' d' : Coefficient) :
    normal F N P a b c d + normal F N P a' b' c' d' =
      normal F N P (a + a') (b + b') (c + c') (d + d') := by
  simp only [normal, add_smul]
  abel

/-- Multiply a stabilized contribution by an external localization weight. -/
theorem normal_smul (r a b c d : Coefficient) :
    r • normal F N P a b c d = normal F N P (r * a) (r * b) (r * c) (r * d) := by
  simp only [normal, smul_add, smul_smul]

end

variable {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, I.integrate 1 _ stable z = 0 → z = 0)

include L in
/-- On the one-marked component the Hodge class equals the cotangent at the node. -/
theorem handle_boundary :
    ellipticBoundary N handleStable = P.psi 1 _ handleStable none := by
  have h := congrArg (C.rename 1 _ _ GenusOnePsi.stableArity handleStable (finSuccEquiv 0)) L.hp
  rw [P.rename_psi, finSuccEquiv_zero, EllipticPairVolumes.rename] at h
  exact h.symm

include L detect in
/-- The raw separating push of the elliptic node cotangent has volume one
in units of the marked cotangent square. -/
theorem attach_psi :
    attach F P 0 0 (P.psi 1 _ handleStable none) = P.psi 1 _ stable 0 ^ 2 := by
  have h := EllipticPairVolumes.integral U F N P L handleStable
    (Pi.single none 1) 0 (by decide)
  rw [P.monomial_single, pow_one, pow_zero, mul_one, show moment
    (Pi.single none 1 : Option (Fin 0) → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  have ht : I.integrate 0 _ zero_option_fin_two 1 = 1 := by
    let e : Option (Fin 2) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [← I.integrate_rename 0 _ _ zero_option_fin_two PsiBoundaryExpansion.tailStable e,
      map_one, L.vol]
  simp only [attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, rationalTail_eq, and_self, if_true, pow_two]
  apply sub_eq_zero.mp
  apply detect
  · apply Submodule.sub_mem
    · apply C.rename_degree
      exact F.push_degree 1 0 _ _ handleStable _ 1 _
        (tmul_mem_tensorDegree _ _ (j := 0) (P.psi_degree 1 _ handleStable none)
          SetLike.GradedOne.one_mem)
    · exact SetLike.mul_mem_graded (P.psi_degree 1 _ stable 0) (P.psi_degree 1 _ stable 0)
  rw [map_sub, I.integrate_rename, F.integrate_push 1 0, I.tensorIntegral_tmul, h, ht,
    EllipticPairClassicalComparison.pair L, mul_one, sub_self]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

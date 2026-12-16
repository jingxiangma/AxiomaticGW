/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicStabilization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBackground

/-! # The cotangent pairing after forgetting an unmarked rational tip

The old cotangent annihilates the top-degree remainder of stabilization.
The dilaton term and the three translations then give the same factor of
three multiplying the four classical cotangent weights.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicForgottenPairing

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassicalAncestors (weight)
open PrimitiveCubicAction (vertex)

/-- The Euler-normalized contribution of the genus-two marked endpoint when
the other endpoint is unmarked. The tangent character is taken at this vertex. -/
theorem pairing (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (H : PrimitiveCubicAction.Moments X F P I) (N : NonseparatingPushforward C I)
    (K : PsiForgetFormula P) (hK : PsiBoundaryExpansion.TailCompatible K S N)
    (i : Index X) (u : Coefficientˣ)
    (hi : (request X).euler i = (u : Coefficient) * ((request X).tangentSum i - (u : Coefficient)))
    (hp : vertex X F i (stable 1).option =
      C.forget 2 (Fin 1) (stable 1) (vertex X F i (stable 1)))
    (hk : P.kappa U 2 (Fin 1) (stable 1) 0 = 3) :
    (request X).euler i * I.integrate 2 _ (stable 1) (P.psi 2 _ (stable 1) 0 *
      UnstableTailLocalization.unmarked P U (stable 1) u (vertex X F i (stable 1).option)) =
      -1 / 384 := by
  have ht := PrimitiveCubicStabilization.forgotten P U _ _ u hp hk
  have hz := I.integrate_of_degree_ne 2 _ (stable 1) _ _
    (SetLike.mul_mem_graded (P.psi_degree 2 _ (stable 1) 0) ht) (by decide)
  have hs : I.integrate 2 _ (stable 1) (P.psi 2 _ (stable 1) 0 * vertex X F i (stable 1)) =
      weight X i 1 := by
    simpa only [Fin.val_zero, Fin.val_one, zero_add, pow_one] using
      (H.single i 0).trans (PrimitiveCubicSmooth.single_eq X i 1)
  have he (m : Fin 3) : PrimitiveCubicSmooth.pair X i (m.val + 2) =
      3 * weight X i (m.val + 2) :=
    PrimitiveCubicSmooth.pair_eq X i ⟨m.val + 2, by omega⟩
  simp only [mul_add, mul_smul_comm, Finset.mul_sum, map_add, map_smul, smul_eq_mul,
    map_sum, hs, PrimitiveCubicForget.integrate_translation P U S N K hK, H.extra, he] at hz
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    pow_one] at hz
  have hw := PrimitiveCubicBackground.smooth X i u u.ne_zero hi
  apply mul_left_cancel₀ u.ne_zero
  linear_combination (request X).euler i * hz - 3 * hw

end AxiomaticGW.GKM.PrimitiveCubicForgottenPairing

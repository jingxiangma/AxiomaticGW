/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliLoop
public import AxiomaticGW.Tautological.ForgetfulIntegrals
public import AxiomaticGW.Tautological.ForgetfulKappa

/-! # Two forgotten translation markings at a stable vertex -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open PsiBoundaryExpansion TensorProduct EquivariantCoefficients PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C)

include Q hK H in
/-- Push the two actual new-marking squares successively. In the first push the
new cotangent annihilates the section correction to the retained square. -/
theorem two_forgotten (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    U.push g S h (U.push g (Option S) h.option
      (P.psi g (Option (Option S)) h.option.option (some none) ^ 2 *
        P.psi g (Option (Option S)) h.option.option none ^ 2)) =
      P.kappa U g S h 1 ^ 2 + P.kappa U g S h 2 := by
  classical
  have hz := newPsi_mul_tailPush F P h.option (none : Option S)
    (P.psi g (Option S) h.option none ^ 1)
  have htail : tailPush F h.option none (P.psi g (Option S) h.option none ^ 1) *
      P.psi g (Option (Option S)) h.option.option none ^ 2 = 0 := by
    rw [mul_comm, pow_two, mul_assoc, hz, mul_zero]
  have he := forget_psi_pow_succ F N P K hK H h.option (none : Option S) 1
  rw [show (1+1 : ℕ) = 2 by decide] at he
  have hinner : U.push g (Option S) h.option
      (P.psi g (Option (Option S)) h.option.option (some none) ^ 2 *
        P.psi g (Option (Option S)) h.option.option none ^ 2) =
      P.psi g (Option S) h.option none ^ 2 * P.kappa U g (Option S) h.option 1 := by
    change _ = _ * U.push g (Option S) h.option (_ ^ 2)
    rw [← U.projection_formula, he, sub_mul, htail, sub_zero]
  rw [hinner, mul_comm, Q.push_kappa_mul_newPsi N P K hK H g S h 1 1, pow_two]

/-- Cubic translation and two unordered quadratic translations together produce exactly
half the square of the first kappa class at every stable genus and arity. -/
theorem translated_vertex {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (X : SurfaceTarget) (i : BlowupQuantumIdempotents.Index X)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    (coeff 2 (ClassicalBernoulliLoop.translation X i) ^ 2 / 2) ⊗ₜ[ℚ]
      U.push g S h (U.push g (Option S) h.option
        (P.psi g (Option (Option S)) h.option.option (some none) ^ 2 *
          P.psi g (Option (Option S)) h.option.option none ^ 2)) +
      (coeff 3 (ClassicalBernoulliLoop.translation X i)) ⊗ₜ[ℚ]
        U.push g S h (P.psi g (Option S) h.option none ^ 3) =
      (EllipticClassicalDiagonal.diagonal X i ^ 2 / 2) ⊗ₜ[ℚ] (P.kappa U g S h 1 ^ 2) := by
  rw [two_forgotten U F N P K Q hK H, TensorProduct.tmul_add,
    (ClassicalBernoulliLoop.translation_coefficients X i).2.2,
    ClassicalBernoulliLoop.cubic_translation, TensorProduct.neg_tmul]
  change _ + _ + -(_ ⊗ₜ[ℚ] P.kappa U g S h 2) = _
  exact add_neg_cancel_right _ _

end AxiomaticGW.GKM.GenusTwoClassicalQuadratic

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GenusTwoLocalizationIntegrand

/-! # Scalar extension of marked genus-two Hodge integrals

The class map preserves every cotangent line. Compatibility with the trace on
rational classes then determines the trace on the whole tensor product.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoLocalizationClass
open TensorProduct

variable {K : Type} [Field K] [CharZero K] {CQ : StableCurveCohomology ℚ}
    {C : StableCurveCohomology K}

/-- Scalar extension at a specified arity, preserving cotangent lines and proper pushforward. -/
structure MarkedBaseChange (PQ : PsiClasses CQ) (IQ : StableCurveIntegration CQ)
    (P : PsiClasses C) (I : StableCurveIntegration C) (n : ℕ) where
  /-- Class realization after extending the field of coefficients. -/
  lift : (K ⊗[ℚ] (CQ.H 2 (Fin n))) →ₐ[K] C.H 2 (Fin n)
  /-- Each labelled cotangent line is defined over the rationals. -/
  psi (i : Fin n) : lift (1 ⊗ₜ[ℚ] PQ.psi 2 _ (stable n) i) = P.psi 2 _ (stable n) i
  /-- Integration on classes coming from the rational curve theory. -/
  trace (v : CQ.H 2 (Fin n)) : I.integrate 2 _ (stable n) (lift (1 ⊗ₜ[ℚ] v)) =
    (IQ.integrate 2 _ (stable n) v : K)

namespace MarkedBaseChange
variable {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ} {P : PsiClasses C}
    {I : StableCurveIntegration C} {n : ℕ} (B : MarkedBaseChange PQ IQ P I n)

/-- The induced map on rational cohomology sends a class to its scalar extension. -/
def rational : CQ.H 2 (Fin n) →+* C.H 2 (Fin n) :=
  B.lift.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

/-- Scalar extension preserves the complete labelled cotangent monomial. -/
theorem monomial (p : Fin n → ℕ) :
    B.rational (PQ.monomial 2 _ (stable n) p) = P.monomial 2 _ (stable n) p := by
  simp only [PsiClasses.monomial, map_prod, map_pow]
  exact Finset.prod_congr rfl (fun i _ ↦ congrArg (· ^ p i) (B.psi i))

/-- The trace on all scalar-extended classes follows by tensor linearity. -/
theorem integrate_lift (z : K ⊗[ℚ] (CQ.H 2 (Fin n))) :
    I.integrate 2 _ (stable n) (B.lift z) = integrate IQ n z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul c v =>
    have h : c ⊗ₜ[ℚ] v = c • ((1 : K) ⊗ₜ[ℚ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, B.trace, smul_eq_mul]
    simp only [integrate, ← h, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Rat.smul_def]
    ring

/-- On a component with no flags, the two Hodge Euler factors pair with precisely the
supplied marking powers. The order of the factors is the one used by the native integrand. -/
theorem pair_hodge (B : MarkedBaseChange PQ IQ P I 2) (D : HodgeClasses CQ)
    (p : Fin 2 → ℕ) (u v : K) :
    I.integrate 2 _ (stable 2)
      (B.lift (hodgeFactor D 2 v * hodgeFactor D 2 u) * P.monomial 2 _ (stable 2) p) =
      integrate IQ 2 (integrand D PQ [p 0, p 1] u v Fin.elim0) := by
  rw [← B.monomial p]
  change I.integrate 2 _ _ (B.lift _ * B.lift (1 ⊗ₜ[ℚ] _)) = _
  rw [← map_mul, B.integrate_lift]
  congr 1
  simp only [integrand, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  congr 2

end MarkedBaseChange
end AxiomaticGW.GKM.GenusTwoLocalizationClass

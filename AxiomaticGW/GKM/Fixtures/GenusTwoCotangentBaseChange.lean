/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalAncestors
public import AxiomaticGW.GKM.Fixtures.GenusTwoQuarticNormalization

/-! # One-marked genus-two cotangent integrals after extending coefficients

A comparison sends the rational cotangent line to the localized cotangent line
and commutes with pushforward to a point on rational classes. These two laws
determine all cotangent pairings on the tensor product with the character field.
-/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.GenusTwoCotangentBaseChange
open EquivariantCoefficients GenusTwoLocalizationClass TensorProduct

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}

/-- Multiplication on the graph tensor uses the rational action of the localized character ring. -/
local instance : Semiring (Coefficient ⊗[ℚ] (CQ.H 2 (Fin 1))) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  infer_instance

/-- Characters act on the left tensor factor with that same rational structure. -/
local instance : Algebra Coefficient (Coefficient ⊗[ℚ] (CQ.H 2 (Fin 1))) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  exact Algebra.TensorProduct.leftAlgebra

/-- Compatibility of the coefficient extension with the marked cotangent line
and the proper pushforward from the one-point genus-two space. -/
structure Comparison (PQ : PsiClasses CQ) (IQ : StableCurveIntegration CQ)
    (P : PsiClasses C) (I : StableCurveIntegration C) where
  /-- Realization of the scalar-extended rational cohomology in localized cohomology. -/
  lift : (Coefficient ⊗[ℚ] (CQ.H 2 (Fin 1))) →ₐ[Coefficient] C.H 2 (Fin 1)
  /-- The marked cotangent line is defined over the rationals. -/
  psi : lift (1 ⊗ₜ[ℚ] PQ.psi 2 (Fin 1) (stable 1) 0) = P.psi 2 (Fin 1) (stable 1) 0
  /-- Proper pushforward on a rational class commutes with coefficient extension. -/
  trace (v : CQ.H 2 (Fin 1)) : I.integrate 2 (Fin 1) (stable 1) (lift (1 ⊗ₜ[ℚ] v)) =
    (IQ.integrate 2 (Fin 1) (stable 1) v : Coefficient)

namespace Comparison
variable {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C} (B : Comparison PQ IQ P I)

/-- All powers of the one cotangent line commute with the coefficient map. -/
theorem lift_monomial (k : ℕ) :
    B.lift (1 ⊗ₜ[ℚ] PQ.monomial 2 (Fin 1) (stable 1) (fun _ ↦ k)) =
      P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ k) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  simp only [PsiClasses.monomial, Fin.prod_univ_one]
  rw [← B.psi, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]

/-- Localized integration of a pure tensor is its character times its rational integral. -/
theorem trace_tmul (c : Coefficient) (v : CQ.H 2 (Fin 1)) :
    I.integrate 2 (Fin 1) (stable 1) (B.lift (c ⊗ₜ[ℚ] v)) =
      c * (IQ.integrate 2 (Fin 1) (stable 1) v : Coefficient) := by
  have hs : c ⊗ₜ[ℚ] v = c • ((1 : Coefficient) ⊗ₜ[ℚ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, B.trace, smul_eq_mul]

/-- Pairing with any cotangent power is the scalar extension of the rational pairing. -/
theorem pairing_eq (k : ℕ) (z : Coefficient ⊗[ℚ] (CQ.H 2 (Fin 1))) :
    I.integrate 2 (Fin 1) (stable 1) (B.lift z * P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ k)) =
      GenusTwoClassicalAncestors.pairing PQ IQ k z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, map_zero]
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add]
  | tmul c v =>
    letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
    rw [← B.lift_monomial, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      B.trace_tmul, GenusTwoClassicalAncestors.pairing_tmul]
    simp only [PsiClasses.monomial, Fin.prod_univ_one, List.get_cons_zero]

include B in
/-- The rational point-target DVV normalization gives the localized top cotangent integral. -/
theorem integral_eq (dvv : PointTarget.DVVRecursion PQ IQ)
    (vol : IQ.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (one : IQ.integrate 1 (Fin 1) PointTarget.genusOne_one_stable
      (PQ.psi 1 _ PointTarget.genusOne_one_stable 0) = 1 / 24) :
    I.integrate 2 (Fin 1) (stable 1) (P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ 4)) =
      1 / 1152 := by
  rw [← B.lift_monomial, B.trace, GenusTwoQuarticNormalization.integral_eq PQ IQ dvv vol one]
  norm_num

end Comparison
end AxiomaticGW.GKM.GenusTwoCotangentBaseChange

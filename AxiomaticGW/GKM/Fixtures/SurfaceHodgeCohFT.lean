/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.HodgeCohFT
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairGeometry

/-!
# The classical Hodge CohFT in the three producer surface frames

The accepted signed tangent characters determine the metric. The resulting
genus-two, two-insertion class agrees before integration with the unflagged
Hodge localization vertex when both sets of Chern classes are identified by
scalar extension.
-/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.SurfaceHodgeCohFT

open EquivariantCoefficients EllipticClassicalDiagonal EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open HodgeCohFT GenusTwoLocalizationClass TensorProduct
open scoped BigOperators

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient} (H : HodgeChernPolynomial C)

/-- The producer tangent characters as units of the two-character field. -/
def tangentUnit (p : Index X) (j : Fin 2) : Coefficientˣ :=
  Units.mk0 (tangent X p j) (tangent_ne_zero X p j)

/-- The geometric Euler factor is exactly the metric entry's certified reciprocal. -/
theorem product_tangent (p : Index X) :
    (∏ j, tangentUnit X p j) = (accepted X).eulerUnits p := by
  apply Units.ext
  change ↑(∏ j, tangentUnit X p j) = (tables X).euler p
  rw [(accepted X).euler_eq, (tangent_frame X p).2, Fin.prod_univ_two, Units.val_mul]
  rfl

/-- The full degree-zero Hodge theory on the actual held fixed-point frame. -/
def theory : CohFT Coefficient (Index X → Coefficient) C := HodgeCohFT.theory H (tangentUnit X)

section ScalarExtension

variable {K : Type} [Field K] [CharZero K] {C₀ : StableCurveCohomology K}
    (H₀ : HodgeChernPolynomial C₀)
variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C₀} {I : StableCurveIntegration C₀} {n : ℕ}
    (B : MarkedBaseChange PQ IQ P I n) (D : HodgeClasses CQ)

private theorem lift_tmul (s : K) (v : CQ.H 2 (Fin n)) :
    B.lift (s ⊗ₜ[ℚ] v) = s • B.rational v := by
  change _ = s • B.lift ((1 : K) ⊗ₜ[ℚ] v)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Multiplication by one tangent weight converts the total Chern polynomial
at its negative reciprocal to the precise rank-two factor of the native vertex. -/
theorem lift_hodgeFactor (u : Kˣ)
    (h₁ : B.rational (D.first n) = (H₀.total 2 (Fin n) (stable n)).coeff 1)
    (h₂ : B.rational (D.second n) = (H₀.total 2 (Fin n) (stable n)).coeff 2) :
    B.lift (hodgeFactor D n (u : K)) =
      (u : K) • (evaluate H₀ (-↑(u⁻¹))).value 2 (Fin n) (stable n) := by
  rw [hodgeFactor_eq, map_add, map_sub, lift_tmul, lift_tmul, lift_tmul, map_one, one_smul,
    evaluate_genus_two, smul_add, smul_add, smul_smul, smul_smul, ← h₁, ← h₂]
  rw [show (u : K) * (-↑(u⁻¹) : K) = -1 by rw [mul_neg, Units.mul_inv],
    show (u : K) * (-↑(u⁻¹) : K) ^ 2 = (↑(u⁻¹) : K) by
      rw [neg_sq, pow_two, Units.mul_inv_cancel_left]]
  simp only [neg_one_smul, Units.val_inv_eq_inv_val, sub_eq_add_neg]

end ScalarExtension

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C} (D : HodgeClasses CQ)

/-- The genuine CohFT recovers the existing unintegrated two-marked
localization class. The two hypotheses identify the coefficient-extended
Hodge classes in the two input interfaces. -/
theorem two_marked (B : MarkedBaseChange PQ IQ P I 2)
    (h₁ : B.rational (D.first 2) = (H.total 2 (Fin 2) (stable 2)).coeff 1)
    (h₂ : B.rational (D.second 2) = (H.total 2 (Fin 2) (stable 2)).coeff 2)
    (a : Fin 2 → Index X → Coefficient) :
    (theory X H).omega 2 (Fin 2) (stable 2) a =
      GenusTwoClassicalPairGeometry.fixedPointClass X B D (a 0) (a 1) := by
  rw [theory, HodgeCohFT.theory_genus_two, GenusTwoClassicalPairGeometry.fixedPointClass]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_mul]
  change _ = _ • (B.lift (hodgeFactor D 2 (tangentUnit X p 1 : Coefficient)) *
    B.lift (hodgeFactor D 2 (tangentUnit X p 0 : Coefficient)))
  rw [lift_hodgeFactor H B D _ h₁ h₂, lift_hodgeFactor H B D _ h₁ h₂]
  simp only [Fin.prod_univ_two, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ac_rfl

end AxiomaticGW.GKM.SurfaceHodgeCohFT

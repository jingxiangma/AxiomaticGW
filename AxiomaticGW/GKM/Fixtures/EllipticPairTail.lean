/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge

/-! # Cotangent classes at the distal markings of an elliptic cover

When both markings are distal, their cotangents vanish on the trivalent
rational component, before or after the separating pushforward. A lone
distal marking instead replaces the elliptic flag after stabilization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization TensorProduct
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (F : SeparatingPushforward C I) (P : PsiClasses C)
    (a b : ℕ) (x : C.H 1 (Option (Fin 0)))

/-- The ancestor at either original marking restricts to a cotangent on
the rational factor of the separating boundary, hence vanishes there. -/
theorem attach_mul_psi (i : Fin 2) :
    attach F P a b x * P.psi 1 (Fin 2) stable i = 0 := by
  let e : Fin 0 ⊕ Fin 2 ≃ Fin 2 := finSumFinEquiv
  have hr := P.rename_psi 1 _ _ (handleStable.separating zero_option_fin_two) stable e (.inr i)
  rw [show e (.inr i) = i by fin_cases i <;> rfl] at hr
  have hz := psi_pow_zero P zero_option_fin_two (some i) 1 (by decide)
  rw [pow_one] at hz
  change C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable e
    (F.push 1 0 _ _ handleStable zero_option_fin_two
      (x ⊗ₜ[Coefficient] rationalTail P a b)) * _ = 0
  rw [← hr, ← map_mul, mul_comm, ← F.projection_formula 1 0, P.separating_psi_right,
    hz, tmul_zero, zero_mul, map_zero, map_zero]

/-- A positive descendant at the first marking kills the trivalent tail. -/
theorem attach_first_succ : attach F P (a + 1) b x = 0 := by
  simp only [attach, rationalTail_eq, if_neg (show ¬ (a + 1 = 0 ∧ b = 0) by omega),
    LinearMap.comp_apply, map_zero, LinearMap.zero_apply]

/-- A positive descendant at the second marking kills the trivalent tail. -/
theorem attach_second_succ : attach F P a (b + 1) x = 0 := by
  simp only [attach, rationalTail_eq, if_neg (show ¬ (a = 0 ∧ b + 1 = 0) by omega),
    LinearMap.comp_apply, map_zero, LinearMap.zero_apply]

/-- For a split distribution the difference between the moving weight
and the ancestor at the distal marking cancels the smoothing pole. -/
theorem flag_step (y : C.H 1 (Fin 2)) (d : Fin 2 → ℕ) (w : Coefficientˣ) (i : Fin 2) :
    (w : Coefficient) • (y * (P.monomial 1 _ stable d * flag P stable i w)) -
      y * (P.monomial 1 _ stable d * flag P stable i w) * P.psi 1 _ stable i =
        y * P.monomial 1 _ stable d := by
  rw [Algebra.smul_def, mul_comm _ (P.psi 1 _ stable i), ← sub_mul, ← mul_assoc y,
    mul_left_comm, flag_inverse, mul_one]

end AxiomaticGW.GKM.EllipticPairHodge

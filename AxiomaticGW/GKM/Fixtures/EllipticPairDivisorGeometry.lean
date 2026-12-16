/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTail

/-! # Cotangent moments of the two elliptic divisors

Forgetting an extra mark expresses the κ₁ moment on the twice-marked
elliptic curve as a three-marked cotangent integral. Both old cotangents
vanish on the separating divisor with a trivalent rational tail.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairDivisorGeometry

open EquivariantCoefficients EllipticPairVolumes PsiBoundaryExpansion
open EllipticPairStabilization (stable rationalTail_eq)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The section correction in the old cotangent pullback dies against
the square of the forgotten cotangent. The remaining profile is (1, 0, 2)
or (0, 1, 2) according to the old label. -/
theorem kappa_mul_psi (L : Geometry U F N P) (i : Fin 2) :
    I.integrate 1 _ stable (P.kappa U 1 (Fin 2) stable 1 * P.psi 1 _ stable i) =
      2 / 24 := by
  let d : Option (Fin 2) → ℕ := Pi.single (some i) 1 + Pi.single none 2
  have hm : moment d 0 = 2 := by
    unfold d
    fin_cases i <;> decide
  have hv := integral U F N P L stable.option d 0 (by decide)
  rw [hm, Nat.cast_ofNat, pow_zero, mul_one] at hv
  simp only [d, P.monomial_add, P.monomial_single, pow_one] at hv
  have hz : tailPush F stable i 1 * P.psi 1 _ stable.option none ^ 2 = 0 := by
    rw [mul_comm, pow_two, mul_assoc, newPsi_mul_tailPush, mul_zero]
  rw [mul_comm, PsiClasses.kappa, ← U.projection_formula, U.integrate_push,
    forget_psi_eq F N P L.K L.hK, sub_mul, hz, sub_zero]
  exact hv

/-- Both marked legs lie on the rational factor in this labelled gluing.
The separating pushforward is raw, without a symmetry multiplier. -/
theorem tail_mul_psi (i : Fin 2) :
    I.integrate 1 _ stable
      (C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
        (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
        (F.push 1 0 (Fin 0) (Fin 2) handleStable zero_option_fin_two 1) *
        P.psi 1 _ stable i) = 0 := by
  have hz := EllipticPairHodge.attach_mul_psi F P 0 0 1 i
  simp only [EllipticPairHodge.attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, rationalTail_eq, and_self, if_true] at hz
  exact (congrArg (I.integrate 1 _ stable) hz).trans (map_zero _)

end AxiomaticGW.GKM.EllipticPairDivisorGeometry

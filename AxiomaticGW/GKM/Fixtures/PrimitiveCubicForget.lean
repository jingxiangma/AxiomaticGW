/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GenusTwoLocalizationClass
public import AxiomaticGW.Tautological.ForgetfulIntegrals

/-! # Forgetting the extra marking in the primitive cubic moment -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicForget

open PsiBoundaryExpansion
open GenusTwoLocalizationClass (stable)

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (P : PsiClasses C) (U : ForgetfulPushforward C I)

/-- The translation insertion of order two, three or four on the extra marking. -/
def translation (z : C.H 2 (Option (Fin 1))) (m : Fin 3) : C.H 2 (Fin 1) :=
  U.push 2 (Fin 1) (stable 1) (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * z)

/-- The new cotangent kills the section correction for the retained cotangent.
The upstairs class may be arbitrary. -/
theorem integrate_translation (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (K : PsiForgetFormula P) (hK : TailCompatible K S N)
    (z : C.H 2 (Option (Fin 1))) (m : Fin 3) :
    I.integrate 2 (Fin 1) (stable 1) (P.psi 2 _ (stable 1) 0 * translation P U z m) =
      I.integrate 2 (Option (Fin 1)) (stable 1).option
        (P.psi 2 _ (stable 1).option (some 0) *
          (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * z)) := by
  have hz : tailPush S (stable 1) 0 1 *
      (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * z) = 0 := by
    rw [← mul_assoc, pow_succ' _ (m.val + 1), ← mul_assoc,
      mul_comm (tailPush S (stable 1) 0 1), newPsi_mul_tailPush, zero_mul, zero_mul]
  rw [translation, ← U.projection_formula, U.integrate_push,
    forget_psi_eq S N P K hK, sub_mul, hz, sub_zero]

end AxiomaticGW.GKM.PrimitiveCubicForget

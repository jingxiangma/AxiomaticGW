/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverContribution
public import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One-marked elliptic covers on an oriented wall

The four localization classes are indexed by the elliptic endpoint and the
position of the original marking. At each power at least two, their sum uses
exactly the two adjacent rational two-point coefficients. This holds on the
one-pointed elliptic curve before integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverWall
open EquivariantCoefficients EllipticCoverContribution EllipticCoverStabilization
open PrimitiveCalibrationPowers (placements)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- The outgoing tangent at the left endpoint is `w`. For each choice of
elliptic endpoint, put the mark first at the opposite tip, then on the
contracted elliptic component. -/
def classValue (n : ℕ) (w E eL eR tL tR bL bR : Coefficient) : C.H 1 (Fin 1) :=
  contribution U P ⟨false, n, w, eL, tL, E, bR⟩ +
  contribution U P ⟨true, n, w, eL, tL, E, bL⟩ +
  contribution U P ⟨false, n, -w, eR, tR, E, bL⟩ +
  contribution U P ⟨true, n, -w, eR, tR, E, bR⟩

/-- Among powers at least two, the retained descendant survives only at
power two. This is exactly the collision term in the current placement. -/
private theorem linear_add_two (t w : Coefficient) (m : ℕ) :
    linear t w (m + 2) = 0 ^ m * w⁻¹ := by
  cases m <;> simp only [linear, pow_zero, one_mul, pow_succ, mul_zero, zero_mul]

variable (L : Laws U P)
include L

/-- The Euler placement at the next power gives the fundamental term.
The cotangent also sees the current Euler placement and the next Hodge term. -/
theorem classValue_eq (m : ℕ) (w E eL eR tL tR bL bR : Coefficient)
    (hw : w ≠ 0) (heL : eL ≠ 0) (heR : eR ≠ 0) :
    classValue U P (m + 2) w E eL eR tL tR bL bR =
      normal P (placements E w 0 (m + 1) eL eR bL bR)
        (placements E w 0 m eL eR bL bR - placements E w 0 (m + 1) tL tR bL bR) := by
  simp only [classValue, contribution, scale, Bool.false_eq_true, ↓reduceIte,
    marked_eq, unmarked_eq U P L, normal_smul, normal_add, constant, linear_add_two]
  apply congrArg₂ (normal P)
  all_goals
    simp only [placements, pow_zero, pow_succ, mul_one, mul_zero, add_zero, sub_zero]
    field_simp
  ring

/-- The first descendant adds the moving trace to the class-zero Hodge
correction of the primary two-point tail. -/
theorem classValue_one (w E eL eR tL tR bL bR : Coefficient)
    (hw : w ≠ 0) (heL : eL ≠ 0) (heR : eR ≠ 0) :
    classValue U P 1 w E eL eR tL tR bL bR =
      normal P (placements E w 0 0 eL eR bL bR)
        (E / w * (bR - bL) * (eL + eR) - placements E w 0 0 tL tR bL bR) := by
  simp only [classValue, contribution, scale, Bool.false_eq_true, ↓reduceIte,
    marked_eq, unmarked_eq U P L, normal_smul, normal_add, constant, linear]
  apply congrArg₂ (normal P)
  all_goals
    simp only [placements, pow_zero, pow_one, mul_one]
    field_simp
    ring

/-- On an active surface wall the outgoing weights are opposite. The
resulting Euler and tangent-sum identity cancels the primary cotangent.
An inactive wall has zero edge coefficient and requires no such identity. -/
theorem classValue_zero (w E eL eR tL tR bL bR : Coefficient)
    (hw : w ≠ 0) (heL : eL ≠ 0) (heR : eR ≠ 0)
    (h : E = 0 ∨ eL - eR = w * (tL + tR)) :
    classValue U P 0 w E eL eR tL tR bL bR =
      normal P (E / w * (bR - bL) * (eL + eR)) 0 := by
  simp only [classValue, contribution, scale, Bool.false_eq_true, ↓reduceIte,
    marked_eq, unmarked_eq U P L, normal_smul, normal_add, constant, linear, pow_zero]
  apply congrArg₂ (normal P)
  · field_simp
    ring
  · field_simp
    rcases h with rfl | h
    · ring
    · rw [sub_eq_iff_eq_add.mp h]
      ring

end AxiomaticGW.GKM.EllipticCoverWall

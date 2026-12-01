/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointReplay

/-! # Symbolic and curve-label tests for the native four-primary graph degrees -/

@[expose] public section
namespace AxiomaticGWTest.GKM.PrimitiveFourPointReplay
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open PrimitiveFourPoint (degree)
open AxiomaticGW.GKM.PrimitiveFourPointReplay (insertions)
open AxiomaticGW.GKM.PrimitiveFourPointReplay

/-- The three toric point lifts on a plane line retain their nonconstant character polynomial. -/
theorem plane_character (u : Fin 3 → Coefficient) :
    degree .plane 0 u (insertions .plane (Plane.states 1)) = 3 * x - 6 * y ∧
      Specializes (Plane.equivariant 1) 0 := by
  refine ⟨(Plane.accepted 1 u).symm.trans ?_, Plane.specializes 1⟩
  norm_num [Plane.equivariant, Plane.numerators, Plane.denominators, embed_C, embed_X_zero,
    embed_X_one]
  ring

/-- With the same labelled E₁ insertions the two exceptional directions give different answers.
Changing the insertions to E₂ recovers −1 on the second exceptional curve. -/
theorem exceptional_labels (u : Fin 5 → Coefficient) :
    degree .blowupTwo 0 u (insertions .blowupTwo (TwoBlowups.states 0)) = -1 ∧
    degree .blowupTwo 1 u (insertions .blowupTwo (TwoBlowups.states 1)) = 0 ∧
    degree .blowupTwo 1 u (insertions .blowupTwo (TwoBlowups.states 2)) = -1 := by
  refine ⟨(TwoBlowups.accepted 0 u).symm.trans ?_, (TwoBlowups.accepted 1 u).symm.trans ?_,
    (TwoBlowups.accepted 2 u).symm.trans ?_⟩
  all_goals norm_num [TwoBlowups.equivariant, TwoBlowups.numerators, TwoBlowups.denominators,
    embed_C]

end AxiomaticGWTest.GKM.PrimitiveFourPointReplay

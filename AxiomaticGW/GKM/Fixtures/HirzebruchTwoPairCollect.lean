/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStepWeights
import Mathlib.Tactic.Module

/-! # Collecting the nonzero cotangent increments of an oriented wall
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients

variable {V : Type} [AddCommGroup V] [Module Coefficient V]
    (w t A A' B B' : Coefficient) (a b : ℕ) (D R S J T : V)

/-- The coefficient of the diagonal includes the collision in which a
four-pointed rational tail carries both forgotten flags and the old mark. -/
private theorem diagonal_increment (hw : w ≠ 0) :
    let e := w*t
    let f := -w*(t+w)
    let d := 4*(t+w/2)/w^4 * e / 2
    let k := (-1/w^2)^2*e*f
    let c := (-1/w^2)^2*e^2
    (-d)*0^a*A + d*(w/2)^a*A' - k/(2*w)*0^a*A + k/w*0^a*A' -
      k/(2*w)*(-w)^a*A + c/w*0^a*A + c/2*(if a = 1 then 1 else 0)*A -
      c/w*w^a*A' = raisedTwo w t A A' a := by
  dsimp only
  by_cases ha : a = 0
  · subst a
    simp only [pow_zero, raisedTwo, if_true, Nat.zero_ne_one, if_false]
    field_simp
    ring
  rw [raisedTwo, if_neg ha, zero_pow ha, oppositeWeight, sameWeight]
  split <;> field_simp <;> ring

set_option maxHeartbeats 1200000 in
-- The eleven nontrivial placement terms contribute to five different classes.
/-- Group the nonzero cotangent differences from the double cover, chain and
star. The cycle contributes zero. No linear independence of classes is needed. -/
theorem collect_increment (hw : w ≠ 0) :
    let e := w*t
    let f := -w*(t+w)
    let d := 4*(t+w/2)/w^4 * e / 2
    let k := (-1/w^2)^2*e*f
    let c := (-1/w^2)^2*e^2
    (d*(-w/2)*A*B) • ((0^a * (w/2)⁻¹) • D) +
    (d*A'*B) • ((w/2)^a • D) +
    (k*w/(-2*w)*A*B) • ((0^a * w⁻¹) • D) +
    (k*w/w^2*A'*B) • ((0:Coefficient)^a • (D + (-w) • S)) +
    (k*w*A'*B') • ((0^a * 0^b * (1/(-w)^2)) • T) +
    (k/(-2*w)*A*B) • ((-w)^a • (D + (-w-w) • S)) +
    (k/w^2*A*B') • ((-w * ((-w)^a * 0^b)) • T) +
    (c*w^2/2*A*B) • ((0:Coefficient)^a • ((2*w⁻¹) • R + (2*(w⁻¹)^3) • D) +
      ((if a = 1 then 1 else 0 : Coefficient) * (w⁻¹)^2) • D) +
    (c*(-w)*A*B') • ((0^a * (w^b * w⁻¹)) • J) +
    (c*(-w)*A'*B) • (w^a • (R + (w⁻¹)^2 • D)) +
    (c*A'*B') • ((w^a * w^b) • J) =
      wallIncrement w t A A' B B' a b D R S J T := by
  dsimp only [wallIncrement, raisedOne, edgeScale]
  rw [← diagonal_increment w t A A' a hw]
  simp only [smul_add, smul_smul]
  -- Use the canonical natural-number algebra for scalar normalization
  -- instead of the definitionally different localization instance.
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  match_scalars <;> field_simp <;> ring


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

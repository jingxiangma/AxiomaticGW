/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.SurfaceReplay

/-! # The tangent representation along the exceptional wall of F₁

Use the fixed point indices of the producer. The certified Euler column
and the restriction of the first Chern class determine the product and
sum of the two tangent characters in either orientation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients Matrix
open SurfaceReplay.OneBlowup (tables accepted)

/-- Euler factor from the replayed table, zero outside the four fixed points. -/
def pointEuler (i : ℕ) : Coefficient :=
  if hi : i < 4 then tables.euler ⟨i, hi⟩ else 0

/-- The tangent product at the distinguished endpoint. -/
theorem pointEuler_near (r : Bool) :
    pointEuler (if r then 3 else 1) = (wallWeight r : Coefficient) * transverse r := by
  rw [pointEuler, dif_pos (by cases r <;> decide), accepted.euler_eq]
  cases r
  · rfl
  · exact mul_comm x (y - x)

/-- Reversing the wall negates its tangent and shifts the transverse character. -/
theorem pointEuler_far (r : Bool) :
    pointEuler (if r then 1 else 3) =
      -(wallWeight r : Coefficient) * (transverse r + (wallWeight r : Coefficient)) := by
  rw [pointEuler, dif_pos (by cases r <;> decide), accepted.euler_eq]
  cases r
  · change x * (y - x) = -(x - y) * (y + (x - y))
    ring
  · change (x - y) * y = -(y - x) * (x + (y - x))
    ring

/-- Restrict the imported first Chern class, using zero outside the fixed point table. -/
def pointTangentSum (i : ℕ) : Coefficient :=
  if hi : i < 4 then (tables.restrictions *ᵥ tables.c1) ⟨i, hi⟩ else 0

/-- The Hodge numerator uses the two tangent characters at the same endpoint. -/
theorem pointTangentSum_near (r : Bool) :
    pointTangentSum (if r then 3 else 1) =
      (wallWeight r : Coefficient) + transverse r := by
  rw [pointTangentSum, dif_pos (by cases r <;> decide), accepted.c1_eq]
  cases r
  · exact (sub_add_cancel x y).symm
  · exact (sub_add_cancel y x).symm

end AxiomaticGW.GKM.HirzebruchTwoWindow

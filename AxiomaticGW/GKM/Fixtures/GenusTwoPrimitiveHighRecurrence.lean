/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighReduction

/-! # A polynomial recurrence for every higher primitive genus-two descendant

At positive offset from the fifth descendant the two marks lie on opposite ends
of the edge. All six possible signed flag characters are roots of one polynomial.
Summing its recurrence over the primitive walls preserves the full torus action.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveHigh

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveCalibrationEdges (fan wall tangent Active)
open BlowupQuantumIdempotents (Index Direction)

variable {R : Type*} [CommRing R]

/-- First elementary symmetric polynomial of the three squared flag characters. -/
def sigma1 (u v : R) : R := u ^ 2 + v ^ 2 + (u - v) ^ 2

/-- Second elementary symmetric polynomial of the three squared flag characters. -/
def sigma2 (u v : R) : R := u ^ 2 * v ^ 2 + u ^ 2 * (u - v) ^ 2 + v ^ 2 * (u - v) ^ 2

/-- Product of the three squared flag characters. -/
def sigma3 (u v : R) : R := u ^ 2 * v ^ 2 * (u - v) ^ 2

private theorem flag_square (X : SurfaceTarget) (t : Fin 3) :
    tangent X t ^ 2 = x ^ 2 ∨ tangent X t ^ 2 = y ^ 2 ∨ tangent X t ^ 2 = (x - y) ^ 2 := by
  let f := ((fan X).edges (wall X t)).weight
  have hf : f = ![1, 0] ∨ f = ![-1, 0] ∨ f = ![0, 1] ∨ f = ![0, -1] ∨ f = ![1, -1] := by
    cases X <;> revert t <;> decide +kernel
  change (CurveConventionCertificate.character f) ^ 2 = _ ∨
    (CurveConventionCertificate.character f) ^ 2 = _ ∨
    (CurveConventionCertificate.character f) ^ 2 = _
  rcases hf with h | h | h | h | h
  all_goals rw [h]
  all_goals norm_num [CurveConventionCertificate.character] <;> ring_nf
  all_goals simp only [or_true]

private theorem flag_power_recurrence (u v w : R)
    (hw : w ^ 2 = u ^ 2 ∨ w ^ 2 = v ^ 2 ∨ w ^ 2 = (u - v) ^ 2) (m : ℕ) :
    w ^ (m + 7) =
      sigma1 u v * w ^ (m + 5) - sigma2 u v * w ^ (m + 3) + sigma3 u v * w ^ (m + 1) := by
  have h : (w ^ 2 - u ^ 2) * (w ^ 2 - v ^ 2) * (w ^ 2 - (u - v) ^ 2) = 0 := by
    rcases hw with h | h | h <;> rw [h] <;> simp only [sub_self, zero_mul, mul_zero]
  have hp := congrArg (w ^ (m + 1) * ·) h
  rw [mul_zero] at hp
  simp only [sigma1, sigma2, sigma3]
  linear_combination hp

private theorem wall_recurrence (X : SurfaceTarget) (t : Fin 3)
    (E el sl er sr bl br : Coefficient) (m : ℕ) :
    let W := highWall E (tangent X t) el sl er sr bl br
    W (m + 7) = sigma1 x y * W (m + 5) - sigma2 x y * W (m + 3) + sigma3 x y * W (m + 1) := by
  have hw := flag_square X t
  have hneg : (-tangent X t) ^ 2 = (tangent X t) ^ 2 := by ring
  dsimp only
  unfold highWall
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, zero_div, sub_zero]
  rw [flag_power_recurrence x y _ hw m, flag_power_recurrence x y _ (hneg.symm ▸ hw) m]
  ring

/-- Six consecutive positive offsets determine the entire tail over the polynomial ring.
The offset-zero collision has already been removed at each index in this equality. -/
theorem value_recurrence (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) :
    value X d (m + 7) j =
      sigma1 x y * value X d (m + 5) j - sigma2 x y * value X d (m + 3) j +
      sigma3 x y * value X d (m + 1) j := by
  simp only [value_walls, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : Active X d t
  · simp only [if_pos h]
    exact wall_recurrence X t _ _ _ _ _ _ _ m
  · simp only [if_neg h, mul_zero, sub_zero, add_zero]

end AxiomaticGW.GKM.GenusTwoPrimitiveHigh

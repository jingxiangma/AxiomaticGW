/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryLinear
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSum

/-! # Oriented boundary coefficients at twice the exceptional class

The divisor projection retains four elliptic chains, the elliptic split
of a double cover and one parallel cycle in each orientation. The other
two slots have two nodes. Their graph constants are still included in
the table so that no support is suppressed before stabilization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryWeights

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (wallWeight transverse transverse_ne graphConstant vertexConstant
  constantSource restriction pointEuler_near pointEuler_far wallFactor_one wallFactor_two)
open HirzebruchTwoMarkedBoundaryLinear (coefficient)
open HirzebruchTwoMarkedSupport (incidence symmetry_eq symmetry)
open HirzebruchTwoMarkedSum (image)

local notation "R" => SurfaceFrames.OneBlowup.request.restrictions

/-- The two transverse weights differ by the tangent character of the wall. -/
theorem opposite (r : Bool) :
    transverse (!r) = transverse r + (wallWeight r : Coefficient) := by
  cases r <;> simp only [transverse, wallWeight, Units.val_mk0, Bool.not_false, Bool.not_true,
    add_sub_cancel]

/-- The native constant monomials in slots 7–14, including the automorphism
orders but before evaluating the marking or projecting the stabilized class. -/
def weights (w t u : Coefficient) : Fin 8 → Coefficient :=
  ![4 * (t + u) * t * u / w ^ 4, t * u ^ 2 / w ^ 3, t * u ^ 2 / w ^ 3,
    t * u ^ 2 / w ^ 4, t * u ^ 2 / (2 * w ^ 5), t * u ^ 2 / (2 * w ^ 4),
    t ^ 2 * u / (4 * w ^ 4), -(t ^ 2 * u) / (2 * w ^ 5)]

set_option maxHeartbeats 1200000 in
-- Each graph requires normalizing its filter, symmetry, Euler and flag factors.
/-- Compute all sixteen rational functions from the literal incidence filters. -/
theorem constants (r : Bool) (i : Fin 8) :
    graphConstant r (incidence r (i.natAdd 7)) =
      weights (wallWeight r) (transverse r) (transverse (!r)) i := by
  rw [graphConstant, symmetry_eq]
  have hw := (wallWeight r).ne_zero
  have ht := transverse_ne r
  have hu := transverse_ne (!r)
  have hn := pointEuler_near r
  have hf := pointEuler_far r
  rw [← opposite] at hf
  have h₁ := wallFactor_one r
  have h₂ : HirzebruchTwoWindow.wallFactor 2 =
      2 * (transverse r + transverse (!r)) / (wallWeight r : Coefficient) ^ 4 := by
    rw [wallFactor_two r, opposite]
    ring
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn hf <;> fin_cases i <;>
    simp +decide [incidence, symmetry, weights, vertexConstant, constantSource, List.zipIdx,
      hn, hf, h₁, h₂] <;>
    field_simp <;> ring

/-- Only the unit and exceptional components of the flat state survive
restriction to either endpoint. -/
theorem marking (r : Bool) (a : Fin 4 → Coefficient) (i : Fin 8) :
    let p := a 0 + transverse r * a 2
    let q := a 0 + transverse (!r) * a 2
    (∑ j, R (image r (i.natAdd 7)) j * a j) = ![p, p, q, p, p, q, p, q] i := by
  have val (b : Bool) :
      (∑ j, restriction b j * a j) = a 0 + transverse b * a 2 := by
    cases b <;> simp +decide [restriction, transverse, SurfaceFrames.OneBlowup.request,
      Fin.sum_univ_succ, Matrix.cons_val_three]
  dsimp only
  rw [← val, ← val]
  cases r <;> fin_cases i <;> rfl

/-- The separating divisor coefficient with the original marking on either side. -/
theorem sep_eq (r : Bool) (a : Fin 4 → Coefficient) :
    let w := (wallWeight r : Coefficient)
    let t := transverse r
    let u := transverse (!r)
    let p := a 0 + t * a 2
    let q := a 0 + u * a 2
    (∑ i : Fin 8, graphConstant r (incidence r (i.natAdd 7)) *
      (∑ j, R (image r (i.natAdd 7)) j * a j) * (if i.val < 6 then coefficient r i else 0)) =
      t * u / (2 * w ^ 4) * ((8 * t + 6 * u) * p - 5 * u * q) := by
  dsimp only
  simp only [constants, marking]
  simp +decide [weights, coefficient, Fin.sum_univ_succ]
  field_simp [(wallWeight r).ne_zero]
  ring

/-- The irreducible divisor coefficient comes from the cycle marked at its elliptic vertex. -/
theorem loop_eq (r : Bool) (a : Fin 4 → Coefficient) :
    let w := (wallWeight r : Coefficient)
    let t := transverse r
    let u := transverse (!r)
    let p := a 0 + t * a 2
    (∑ i : Fin 8, graphConstant r (incidence r (i.natAdd 7)) *
      (∑ j, R (image r (i.natAdd 7)) j * a j) * (if i.val < 6 then 0 else coefficient r i)) =
      t ^ 2 * u / (4 * w ^ 4) * p := by
  dsimp only
  simp only [constants, marking]
  simp +decide [weights, coefficient, Fin.sum_univ_succ]

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryWeights

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineFullSquares
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineProperKeys

/-! # Calibrated point-free two-marked descendants of twice the strict line

The sixteen full-class square values and forty proper-class values enter the original
ordered mixed-marking polynomials. Their values are computed on the two-point blowup.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineInterior
open SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (terminals)

/-- Full-class and proper-class ancestor values in original calibration order. -/
def ancestorValues : Fin 56 → ℚ := Fin.addCases (m := 16) (n := 40) fullValues properValues

theorem ancestor_values (j : Fin 56) :
    ancestorValueWith terminals (key j) = ancestorValues j := by
  refine Fin.addCases (m := 16) (n := 40) ?_ ?_ j
  · intro k
    simp only [ancestorValues, Fin.addCases_left]
    change SurfaceGenusTwo.ancestorValue low (fullKey k) = fullValues k
    exact full_accepted k
  · intro k
    simpa only [ancestorValues, Fin.addCases_right] using proper_accepted k

/-- The four ordinary values of the point-free frame, distinguished by the unit powers. -/
def values (j : Fin 32) : ℚ :=
  let a := BlowupTwoMixedExceptionalInteriorPairs.first j
  let b := BlowupTwoMixedExceptionalInteriorPairs.second j
  match a.label, b.label with
  | .unit, .unit => 27/1280
  | .unit, _ => if a.psi = 2 then -3/80 else -37/1920
  | _, .unit => if b.psi = 2 then -3/80 else -37/1920
  | _, _ => -7/160

/-- Values obtained by the original mixed calibration at each ordered pair. -/
theorem accepted (j : Fin 32) : queryValue? 0 (requests j) = some (values j) := by
  rw [query_from_ancestors]
  simp only [ancestor_values]
  fin_cases j <;> decide +kernel

/-- A target-side witness for the genus-two reconstruction theorem. -/
theorem checked (j : Fin 32) : CheckedDescendant 0 (requests j) (values j) :=
  .mixed (accepted j)

end AxiomaticGW.BlowupTwoDoubleLineInterior

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineProperKeys
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleExceptionalInteriorPairs.Tails
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperFrame

/-! # Proper ruling squares already occurring in doubled-line and exceptional calibrations

Three constant and six strict-line keys agree with the doubled strict-line frame.
Another six lie on the indicated primitive exceptional curve and use the earlier axis calculation.
The exceptional boundary table and the strict-line table are compared at the original evaluator.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior.SharedSquares
open SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (terminals terminals_eq)
open BlowupTwoRuling (X)

/-- Positions in the thirty-square frame of the constant and strict-line overlaps. -/
def lineIndex : Fin 9 → Fin 30 := ![4, 5, 6, 24, 25, 26, 27, 28, 29]

private def lineSource (i : Fin 2) : Fin 9 → Fin 40 :=
  if i = 0 then ![4, 9, 14, 19, 20, 21, 22, 30, 37]
  else ![4, 14, 9, 23, 25, 24, 26, 30, 39]

/-- Values of the constant and strict-line squares in relative labeling. -/
def lineValues : Fin 9 → ℚ :=
  ![-1/960, -1/2880, -1/2880, 1/240, 1/240, 1/240, 5/576, 0, 17/960]

/-- Transport on equal full marked keys of the doubled strict-line calibration. -/
theorem line_values (i : Fin 2) (j : Fin 9) :
    ancestorValueWith terminals (properKey i (squareIndex (lineIndex j))) = lineValues j := by
  have h : properKey i (squareIndex (lineIndex j)) =
      BlowupTwoDoubleLineInterior.key (Fin.natAdd 16 (lineSource i j)) := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [h, BlowupTwoDoubleLineInterior.proper_accepted]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Positions of the six remaining overlaps with the doubled exceptional calibration. -/
def exceptionalIndex : Fin 6 → Fin 30 := ![12, 13, 14, 15, 20, 22]

private def exceptionalSource : Fin 6 → Fin 17 := ![5, 6, 7, 8, 12, 16]

/-- Values of the six primitive exceptional squares. -/
def exceptionalValues : Fin 6 → ℚ := ![0, 1/240, 0, -5/576, 0, -17/960]

/-- The local table used on the exceptional face agrees with the full ruling evaluator. -/
theorem exceptional_values (i : Fin 2) (j : Fin 6) :
    ancestorValueWith terminals (properKey i (squareIndex (exceptionalIndex j))) =
      exceptionalValues j := by
  let q := BlowupTwoDoubleExceptionalInteriorPairs.tailKey i (exceptionalSource j)
  have h : properKey i (squareIndex (exceptionalIndex j)) = q := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  have he : X.effective.energy q.beta ≤ 1 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [h, ancestorValueWith_eq_of_table 0 1 terminals (fun s _ ↦ terminals_eq s) _ rfl he,
    ← ancestorValueWith_eq_of_table 0 1 BlowupTwoDoubleExceptionalInteriorPairs.boundary
      (fun s _ ↦ BlowupTwoExceptionalPlaneZeroTable.table_eq s) _ rfl he]
  exact (BlowupTwoDoubleExceptionalInteriorPairs.tail_values i (exceptionalSource j)).trans
    (by fin_cases i <;> fin_cases j <;> decide +kernel)

end AxiomaticGW.BlowupTwoRulingInterior.SharedSquares

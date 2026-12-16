/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperLow
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperProducts
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperSquares
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SharedProperSquares
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.Transfer

/-! # The complete proper-class ancestor table for the two ruling pair calibrations -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior
open SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (terminals)

/-- All 68 proper profiles, in the relative labeling of the two ruling classes. -/
def properValues (j : Fin 68) : ℚ :=
  (#[0, -1/960, -1/2880, -1/2880, 49/5760, 0, 0, 0, 0, -1/960,
    0, 0, 0, 0, -1/2880, 0, 0, 0, 0, -1/2880,
    0, -1/320, -1/960, -1/960, 49/1920, 0, 0, 0, 0, 0,
    0, 0, 1/240, 0, -5/576, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1/144,
    0, -17/960, 0, 0, 0, 1/240, 1/240, 1/240, 5/576, 0,
    0, 0, 0, 0, 1/144, 1/144, 1/144, 17/960] : Array ℚ)[j.val]'j.isLt

private theorem square_values (i : Fin 2) (j : Fin 30) :
    ancestorValueWith terminals (properKey i (squareIndex j)) = properValues (squareIndex j) := by
  have cover : ∀ r : Fin 30, (∃ k, NewSquares.index k = r) ∨
      (∃ k, SharedSquares.lineIndex k = r) ∨ ∃ k, SharedSquares.exceptionalIndex k = r := by
    decide +kernel
  rcases cover j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact (NewSquares.accepted i k).trans ((by decide +kernel : ∀ r, NewSquares.values r =
      properValues (NewSquares.slot r)) k)
  · exact (SharedSquares.line_values i k).trans ((by decide +kernel : ∀ r,
      SharedSquares.lineValues r = properValues (squareIndex (SharedSquares.lineIndex r))) k)
  · exact (SharedSquares.exceptional_values i k).trans ((by decide +kernel : ∀ r,
      SharedSquares.exceptionalValues r =
        properValues (squareIndex (SharedSquares.exceptionalIndex r))) k)

/-- Original ancestor reconstruction for every proper key on either ruling. -/
theorem proper_accepted (i : Fin 2) (j : Fin 68) :
    ancestorValueWith terminals (properKey i j) = properValues j := by
  rcases proper_partition j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact (proper_low_values i k).trans ((by decide +kernel : ∀ r, 0 = properValues (lowIndex r)) k)
  · exact (proper_product_values i k).trans ((by decide +kernel : ∀ r,
      productValues r = properValues (productIndex r)) k)
  · exact square_values i k

/-- The signed proper-class contribution in the relative labels of each pencil. -/
def properCorrection (a b : Fin 5) : ℚ :=
  ((coefficients a b).map fun t ↦ t.1 * properValues t.2).sum

/-- After proper-class reconstruction each ordered query has only its full-class ancestor left. -/
theorem query_eq_leading_add_properCorrection (i : Fin 2) (a b : Fin 5) (raisedFirst : Bool) :
    queryValue? 0 (request i (BlowupTwoRuling.label i a) (BlowupTwoRuling.label i b) raisedFirst) =
      some (ancestorValueWith terminals (leading i a b) + properCorrection a b) := by
  rw [query_eq]
  simp only [properCorrection, proper_accepted]

end AxiomaticGW.BlowupTwoRulingInterior

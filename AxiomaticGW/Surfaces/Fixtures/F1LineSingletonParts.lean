/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalHyperplane
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1FiberOneMarkingAncestors
public import AxiomaticGW.Surfaces.Fixtures.F1PlaneLineReduction

/-! # The one-marked square for H = E + F on the first blowup

The cotangent exponent 5 − codim(a) leaves 3 − codim(a) after applying
the square. Each contraction retains the original two curve coordinates.
-/

@[expose] public section
namespace AxiomaticGW.F1LineSingleton
open SurfaceGenusTwo GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X line)
open BlowupF1FiberOneMarking (labels)

/-- Raw lower-genus contractions before multiplication by the boundary coefficients. -/
def graph (j : Fin 4) (i : Fin 10) : ℚ :=
  (boundaryTerm i).1.surfaceDecoratedEval X
    ((CertifiedComponents.bounded X).vertex (fun _ ↦ 0))
    (boundaryTerm i).2 line (fun _ ↦ 3 - (labels j).codimension) (fun _ ↦ labels j)

/-- The leading ancestor requires no choice of genus-two terminal values. -/
theorem leading_eq (v : SurfaceAncestorKey X → ℚ) (j : Fin 4) :
    ancestorValue v (oneMarkingKey line (labels j) (5 - (labels j).codimension)) =
      ∑ i, boundary (boundaryIndex i) * graph j i := by
  have hp : 5 - (labels j).codimension = 3 - (labels j).codimension + 2 := by
    fin_cases j <;> decide +kernel
  rw [hp, ancestorValue_oneMarking_square, oneMarkingSquareValue,
    ← F1HigherExceptionalHyperplane.bounded_vertex_eq]
  rfl

end AxiomaticGW.F1LineSingleton

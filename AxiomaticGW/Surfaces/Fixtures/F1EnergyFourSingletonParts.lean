/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletonParts

/-! # One-marked square terms on 2F and H + E on the first blowup

These two classes both have anticanonical energy four. Each is specified
in the effective basis E, F. A square leaves four powers minus the
codimension of the marked state on the original component.
-/

@[expose] public section
namespace AxiomaticGW.F1EnergyFourSingleton
open SurfaceGenusTwo GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)
open BlowupF1FiberOneMarking (labels)

/-- The two positive-plane classes of energy four, 2F and H + E respectively. -/
def beta (b : Bool) : X.Curve := if b then ![2, 1] else ![0, 2]

/-- Raw contractions on the ten signed boundary graphs in their held order. -/
def graph (b : Bool) (j : Fin 4) (i : Fin 10) : ℚ :=
  (boundaryTerm i).1.surfaceDecoratedEval X
    ((CertifiedComponents.bounded X).vertex (fun _ ↦ 0))
    (boundaryTerm i).2 (beta b) (fun _ ↦ 4 - (labels j).codimension) (fun _ ↦ labels j)

/-- The one-marked square eliminates the terminal table at these four powers. -/
theorem leading_eq (v : SurfaceAncestorKey X → ℚ) (b : Bool) (j : Fin 4) :
    ancestorValue v (oneMarkingKey (beta b) (labels j) (6 - (labels j).codimension)) =
      ∑ i, boundary (boundaryIndex i) * graph b j i := by
  have hp : 6 - (labels j).codimension = 4 - (labels j).codimension + 2 := by
    fin_cases j <;> decide +kernel
  rw [hp, ancestorValue_oneMarking_square, oneMarkingSquareValue,
    ← F1HigherExceptionalHyperplane.bounded_vertex_eq]
  rfl

end AxiomaticGW.F1EnergyFourSingleton

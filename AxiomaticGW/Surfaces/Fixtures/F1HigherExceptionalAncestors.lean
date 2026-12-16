/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalHyperplane

/-! # The remaining one-marked ancestors on 3E and 4E

The exceptional insertion on 3E contributes five nonzero terms in the square
relation. All other contractions for these unit, exceptional and point ancestors
vanish separately. The descendant still receives its calibrated tails.
-/

@[expose] public section
namespace AxiomaticGW.F1HigherExceptional
open SurfaceGenusTwo GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open F1HigherExceptionalHyperplane (X degree beta bounded_vertex_eq)

/-- The three states complementary to the hyperplane. -/
def state : Fin 3 → SurfaceBasisLabel X := ![.unit, .exceptional 0, .point]

/-- The power left on the original marking after removing its cotangent square. -/
def lowered (b : Bool) (j : Fin 3) := degree b - (state j).codimension

/-- Ancestor contributions at the prescribed powers, before adding positive tails. -/
def leading (b : Bool) (j : Fin 3) : ℚ := if b = false ∧ j = 1 then -1/1152 else 0

private def graph (b : Bool) (j : Fin 3) (i : Fin 10) : ℚ :=
  (boundaryTerm i).1.surfaceDecoratedEval X
    ((CertifiedComponents.bounded X).vertex (fun _ ↦ 0))
    (boundaryTerm i).2 (beta b) (fun _ ↦ lowered b j) (fun _ ↦ state j)

private def parts (b : Bool) (j : Fin 3) : Fin 10 → ℚ :=
  if b = false ∧ j = 1 then ![0, 0, 0, -1/576, -1/12, -1/24, 0, -1/24, 0, -1] else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Check all sixty contractions, retaining the inverse pairing and each effective splitting.
private theorem graph_eq (b : Bool) (j : Fin 3) (i : Fin 10) :
    graph b j i = parts b j i := by
  cases b <;> fin_cases j <;> fin_cases i <;> decide +kernel

/-- The ten signed terms determine the leading ancestor without a genus-two seed. -/
theorem main_ancestors (v : SurfaceAncestorKey X → ℚ) (b : Bool) (j : Fin 3) :
    ancestorValue v (oneMarkingKey (beta b) (state j)
      (degree b + 2 - (state j).codimension)) = leading b j := by
  have hp : degree b + 2 - (state j).codimension = lowered b j + 2 := by
    cases b <;> fin_cases j <;> decide +kernel
  rw [hp, ancestorValue_oneMarking_square, oneMarkingSquareValue, ← bounded_vertex_eq]
  change ∑ i, boundary (boundaryIndex i) * graph b j i = _
  simp only [graph_eq]
  cases b <;> fin_cases j <;> decide +kernel

end AxiomaticGW.F1HigherExceptional

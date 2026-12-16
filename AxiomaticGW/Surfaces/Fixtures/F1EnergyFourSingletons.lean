/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1EnergyFourSingletonTails

/-! # Genus-two one-marked descendants at 2F and H + E on F₁

Among these eight requests only the point insertion at H + E has a nonzero
leading ancestor. Its contribution 1/1152 cancels the total rational tail.
Both contributions are evaluated independently in the original surface model.
-/

@[expose] public section
namespace AxiomaticGW.F1EnergyFourSingleton
open SurfaceGenusTwoBlowupDescendants GenusTwoPsiSquare

private def parts (b : Bool) (j : Fin 4) : Fin 10 → ℚ :=
  if b = true ∧ j = 3 then ![0, 0, 0, 1/576, 1/12, 1/24, 0, 1/24, 0, 1] else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Keep the two energy-four classes separate on every one of the ten original graphs.
private theorem graph_eq (b : Bool) (j : Fin 4) (i : Fin 10) :
    graph b j i = parts b j i := by
  cases b <;> fin_cases j <;> fin_cases i <;> decide +kernel

/-- Leading one-marked ancestors at the powers fixed by the dimension equation. -/
def leading (b : Bool) (j : Fin 4) : ℚ := if b = true ∧ j = 3 then 1/1152 else 0

/-- Raw graph terms with every signed boundary coefficient applied. -/
theorem square (b : Bool) (j : Fin 4) :
    (∑ i, boundary (boundaryIndex i) * graph b j i) = leading b j := by
  simp only [graph_eq]
  cases b <;> fin_cases j <;> decide +kernel

/-- Ordinary descendant values in unit, H, E and point order. -/
def values (b : Bool) : Fin 4 → ℚ :=
  if b then ![83/11520, 0, 1/320, 0] else ![25/1152, -21/1280, -29/3840, 13/2880]

/-- The four requests on each class are certified by the original mixed evaluator. -/
theorem accepted (b : Bool) (j : Fin 4) :
    queryValue? 0 (requests b j) = some (values b j) := by
  rw [query_eq, square]
  cases b <;> fin_cases j <;> decide +kernel

end AxiomaticGW.F1EnergyFourSingleton

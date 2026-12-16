/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletonTails

/-! # Genus-two singletons at H = E + F on the first blowup

The square relation and the independent rational-tail calculation yield the
four ordinary mixed descendants. Only the earlier lower-genus component
tables and the original blowup reconstruction enter the arithmetic proof.
-/

@[expose] public section
namespace AxiomaticGW.F1LineSingleton
open SurfaceGenusTwoBlowupDescendants GenusTwoPsiSquare

private def parts : Fin 4 → Fin 10 → ℚ :=
  ![0,
    ![0, 0, 0, 1/72, 2/3, 1/3, 0, 1/3, 0, 8],
    ![0, 0, 0, -1/72, -2/3, -1/3, 0, -1/3, 0, -8],
    ![-5/288, -5/288, 0, -1/96, -1/2, -1/4, 0, -1/4, -5/12, 4]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Each of the forty terms includes all effective splittings and dual labels.
private theorem graph_eq (j : Fin 4) (i : Fin 10) : graph j i = parts j i := by
  fin_cases j <;> fin_cases i <;> decide +kernel

/-- The four signed leading ancestors, before cotangent transfer. -/
def leading : Fin 4 → ℚ := ![0, 1/144, -1/144, -5/288]

/-- The ten raw gluing evaluations enter with the original signed coefficients. -/
theorem square (j : Fin 4) :
    (∑ i, boundary (boundaryIndex i) * graph j i) = leading j := by
  simp only [graph_eq]
  fin_cases j <;> decide +kernel

/-- Reconstructed ordinary values for unit, H, E and point, in that order. -/
def values : Fin 4 → ℚ := ![19/2880, -1/960, 1/960, -1/240]

/-- Each complete ordered request is certified by the mixed descendant evaluator. -/
theorem accepted (j : Fin 4) : queryValue? 0 (requests j) = some (values j) := by
  rw [query_eq, square]
  fin_cases j <;> decide +kernel

end AxiomaticGW.F1LineSingleton

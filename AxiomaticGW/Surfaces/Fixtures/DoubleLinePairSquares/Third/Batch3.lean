/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Third.Batch2

/-! # Original degree-3 vertex equations at positions 64 through 90 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Third

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part64 (j : Fin 8) : equationAt (64 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part72 (j : Fin 8) : equationAt (72 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part80 (j : Fin 8) : equationAt (80 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part88 (j : Fin 3) : equationAt (88 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 27 vertex equations starting at position 64. -/
theorem batch64 : ∀ j : Fin 27, equationAt (64 + j.val) := by
  apply followedBy (P := equationAt) (start := 64) (size := 8) (tail := 19) part64
  apply followedBy (P := equationAt) (start := 72) (size := 8) (tail := 11) part72
  apply followedBy (P := equationAt) (start := 80) (size := 8) (tail := 3) part80
  exact part88

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Third

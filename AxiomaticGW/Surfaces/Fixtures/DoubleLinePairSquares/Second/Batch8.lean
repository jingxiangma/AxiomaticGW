/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch7

/-! # Original degree-2 vertex equations at positions 224 through 235 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part224 (j : Fin 8) : equationAt (224 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part232 (j : Fin 4) : equationAt (232 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 12 vertex equations starting at position 224. -/
theorem batch224 : ∀ j : Fin 12, equationAt (224 + j.val) := by
  apply followedBy (P := equationAt) (start := 224) (size := 8) (tail := 4) part224
  exact part232

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

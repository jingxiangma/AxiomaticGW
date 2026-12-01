/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch1

/-! # Original degree-2 vertex equations at positions 32 through 63 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part32 (j : Fin 8) : equationAt (32 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part40 (j : Fin 8) : equationAt (40 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part48 (j : Fin 8) : equationAt (48 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part56 (j : Fin 8) : equationAt (56 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 32 vertex equations starting at position 32. -/
theorem batch32 : ∀ j : Fin 32, equationAt (32 + j.val) := by
  apply followedBy (P := equationAt) (start := 32) (size := 8) (tail := 24) part32
  apply followedBy (P := equationAt) (start := 40) (size := 8) (tail := 16) part40
  apply followedBy (P := equationAt) (start := 48) (size := 8) (tail := 8) part48
  exact part56

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

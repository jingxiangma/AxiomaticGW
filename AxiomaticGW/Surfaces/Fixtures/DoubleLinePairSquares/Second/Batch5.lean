/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch4

/-! # Original degree-2 vertex equations at positions 128 through 159 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part128 (j : Fin 8) : equationAt (128 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part136 (j : Fin 8) : equationAt (136 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part144 (j : Fin 8) : equationAt (144 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part152 (j : Fin 8) : equationAt (152 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 32 vertex equations starting at position 128. -/
theorem batch128 : ∀ j : Fin 32, equationAt (128 + j.val) := by
  apply followedBy (P := equationAt) (start := 128) (size := 8) (tail := 24) part128
  apply followedBy (P := equationAt) (start := 136) (size := 8) (tail := 16) part136
  apply followedBy (P := equationAt) (start := 144) (size := 8) (tail := 8) part144
  exact part152

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

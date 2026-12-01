/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch5

/-! # Original degree-2 vertex equations at positions 160 through 191 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part160 (j : Fin 8) : equationAt (160 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part168 (j : Fin 8) : equationAt (168 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part176 (j : Fin 8) : equationAt (176 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part184 (j : Fin 8) : equationAt (184 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 32 vertex equations starting at position 160. -/
theorem batch160 : ∀ j : Fin 32, equationAt (160 + j.val) := by
  apply followedBy (P := equationAt) (start := 160) (size := 8) (tail := 24) part160
  apply followedBy (P := equationAt) (start := 168) (size := 8) (tail := 16) part168
  apply followedBy (P := equationAt) (start := 176) (size := 8) (tail := 8) part176
  exact part184

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

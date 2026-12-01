/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch3

/-! # Original degree-2 vertex equations at positions 96 through 127 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part96 (j : Fin 8) : equationAt (96 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part104 (j : Fin 8) : equationAt (104 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part112 (j : Fin 8) : equationAt (112 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part120 (j : Fin 8) : equationAt (120 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 32 vertex equations starting at position 96. -/
theorem batch96 : ∀ j : Fin 32, equationAt (96 + j.val) := by
  apply followedBy (P := equationAt) (start := 96) (size := 8) (tail := 24) part96
  apply followedBy (P := equationAt) (start := 104) (size := 8) (tail := 16) part104
  apply followedBy (P := equationAt) (start := 112) (size := 8) (tail := 8) part112
  exact part120

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

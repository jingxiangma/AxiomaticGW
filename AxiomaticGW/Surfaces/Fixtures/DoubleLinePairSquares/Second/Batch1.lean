/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Frame

/-! # Original degree-2 vertex equations at positions 0 through 31 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part0 (j : Fin 8) : equationAt (0 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part8 (j : Fin 8) : equationAt (8 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part16 (j : Fin 8) : equationAt (16 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute the complete lower-genus vertex equation for each marking and effective splitting.
private theorem part24 (j : Fin 8) : equationAt (24 + j.val) := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Join the checked blocks across the full interval of marked vertices.
/-- The consecutive 32 vertex equations starting at position 0. -/
theorem batch0 : ∀ j : Fin 32, equationAt (0 + j.val) := by
  apply followedBy (P := equationAt) (start := 0) (size := 8) (tail := 24) part0
  apply followedBy (P := equationAt) (start := 8) (size := 8) (tail := 16) part8
  apply followedBy (P := equationAt) (start := 16) (size := 8) (tail := 8) part16
  exact part24

end AxiomaticGW.BlowupTwoDoubleLinePairComponents.Second

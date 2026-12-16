/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftValues

/-! # The shifted H contractions at representative positions 40 through 79 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H.SecondShift

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 8000000 in
-- Recompute each graph including its signed node contractions and extra-point splittings.
/-- The twenty consecutive marked representatives beginning at 40. -/
theorem checked40 (k : Fin 20) : checkedAt (40 + k.val) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 8000000 in
-- Recompute each graph including its signed node contractions and extra-point splittings.
/-- The twenty consecutive marked representatives beginning at 60. -/
theorem checked60 (k : Fin 20) : checkedAt (60 + k.val) := by
  fin_cases k <;> decide +kernel

end AxiomaticGW.BlowupTwoRuling.H.SecondShift

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftValues

/-! # The shifted H contractions at representative positions 160 through 199 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H.SecondShift

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 8000000 in
-- Recompute each graph including its signed node contractions and extra-point splittings.
/-- The twenty consecutive marked representatives beginning at 160. -/
theorem checked160 (k : Fin 20) : checkedAt (160 + k.val) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 8000000 in
-- Recompute each graph including its signed node contractions and extra-point splittings.
/-- The twenty consecutive marked representatives beginning at 180. -/
theorem checked180 (k : Fin 20) : checkedAt (180 + k.val) := by
  fin_cases k <;> decide +kernel

end AxiomaticGW.BlowupTwoRuling.H.SecondShift

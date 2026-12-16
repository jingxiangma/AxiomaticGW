/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 180 through 199 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 180. -/
theorem vanishes180 (k : Fin 20) : vanishesAt (180 + k.val) := by
  fin_cases k
  · exact atSource 180 566 L24Gluing.term566 (by decide +kernel)
  · exact atSource 181 567 L24Gluing.term567 (by decide +kernel)
  · exact atSource 182 568 L24Gluing.term568 (by decide +kernel)
  · exact atSource 183 569 L24Gluing.term569 (by decide +kernel)
  · exact atSource 184 570 L24Gluing.term570 (by decide +kernel)
  · exact atSource 185 571 L24Gluing.term571 (by decide +kernel)
  · exact atSource 186 572 L24Gluing.term572 (by decide +kernel)
  · exact atSource 187 573 L24Gluing.term573 (by decide +kernel)
  · exact atSource 188 578 L24Gluing.term578 (by decide +kernel)
  · exact atSource 189 579 L24Gluing.term579 (by decide +kernel)
  · exact atSource 190 580 L24Gluing.term580 (by decide +kernel)
  · exact atSource 191 581 L24Gluing.term581 (by decide +kernel)
  · exact atSource 192 594 L24Gluing.term594 (by decide +kernel)
  · exact atSource 193 595 L24Gluing.term595 (by decide +kernel)
  · exact atSource 194 596 L24Gluing.term596 (by decide +kernel)
  · exact atSource 195 597 L24Gluing.term597 (by decide +kernel)
  · exact atSource 196 598 L24Gluing.term598 (by decide +kernel)
  · exact atSource 197 599 L24Gluing.term599 (by decide +kernel)
  · exact atSource 198 600 L24Gluing.term600 (by decide +kernel)
  · exact atSource 199 601 L24Gluing.term601 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

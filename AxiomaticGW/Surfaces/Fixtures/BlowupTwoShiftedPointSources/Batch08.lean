/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 140 through 159 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 140. -/
theorem vanishes140 (k : Fin 20) : vanishesAt (140 + k.val) := by
  fin_cases k
  · exact atSource 140 459 L24Gluing.term459 (by decide +kernel)
  · exact atSource 141 470 L24Gluing.term470 (by decide +kernel)
  · exact atSource 142 471 L24Gluing.term471 (by decide +kernel)
  · exact atSource 143 472 L24Gluing.term472 (by decide +kernel)
  · exact atSource 144 489 L24Gluing.term489 (by decide +kernel)
  · exact atSource 145 492 L24Gluing.term492 (by decide +kernel)
  · exact atSource 146 493 L24Gluing.term493 (by decide +kernel)
  · exact atSource 147 495 L24Gluing.term495 (by decide +kernel)
  · exact atSource 148 499 L24Gluing.term499 (by decide +kernel)
  · exact atSource 149 500 L24Gluing.term500 (by decide +kernel)
  · exact atSource 150 501 L24Gluing.term501 (by decide +kernel)
  · exact atSource 151 502 L24Gluing.term502 (by decide +kernel)
  · exact atSource 152 509 L24Gluing.term509 (by decide +kernel)
  · exact atSource 153 510 L24Gluing.term510 (by decide +kernel)
  · exact atSource 154 511 L24Gluing.term511 (by decide +kernel)
  · exact atSource 155 512 L24Gluing.term512 (by decide +kernel)
  · exact atSource 156 513 L24Gluing.term513 (by decide +kernel)
  · exact atSource 157 514 L24Gluing.term514 (by decide +kernel)
  · exact atSource 158 515 L24Gluing.term515 (by decide +kernel)
  · exact atSource 159 516 L24Gluing.term516 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

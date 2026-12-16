/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 160 through 179 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 160. -/
theorem vanishes160 (k : Fin 20) : vanishesAt (160 + k.val) := by
  fin_cases k
  · exact atSource 160 517 L24Gluing.term517 (by decide +kernel)
  · exact atSource 161 518 L24Gluing.term518 (by decide +kernel)
  · exact atSource 162 523 L24Gluing.term523 (by decide +kernel)
  · exact atSource 163 524 L24Gluing.term524 (by decide +kernel)
  · exact atSource 164 525 L24Gluing.term525 (by decide +kernel)
  · exact atSource 165 526 L24Gluing.term526 (by decide +kernel)
  · exact atSource 166 527 L24Gluing.term527 (by decide +kernel)
  · exact atSource 167 528 L24Gluing.term528 (by decide +kernel)
  · exact atSource 168 544 L24Gluing.term544 (by decide +kernel)
  · exact atSource 169 545 L24Gluing.term545 (by decide +kernel)
  · exact atSource 170 546 L24Gluing.term546 (by decide +kernel)
  · exact atSource 171 547 L24Gluing.term547 (by decide +kernel)
  · exact atSource 172 548 L24Gluing.term548 (by decide +kernel)
  · exact atSource 173 550 L24Gluing.term550 (by decide +kernel)
  · exact atSource 174 551 L24Gluing.term551 (by decide +kernel)
  · exact atSource 175 552 L24Gluing.term552 (by decide +kernel)
  · exact atSource 176 553 L24Gluing.term553 (by decide +kernel)
  · exact atSource 177 554 L24Gluing.term554 (by decide +kernel)
  · exact atSource 178 556 L24Gluing.term556 (by decide +kernel)
  · exact atSource 179 565 L24Gluing.term565 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

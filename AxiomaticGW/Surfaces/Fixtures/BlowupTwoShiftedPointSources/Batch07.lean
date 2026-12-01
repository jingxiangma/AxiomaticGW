/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 120 through 139 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 120. -/
theorem vanishes120 (k : Fin 20) : vanishesAt (120 + k.val) := by
  fin_cases k
  · exact atSource 120 409 L24Gluing.term409 (by decide +kernel)
  · exact atSource 121 417 L24Gluing.term417 (by decide +kernel)
  · exact atSource 122 418 L24Gluing.term418 (by decide +kernel)
  · exact atSource 123 419 L24Gluing.term419 (by decide +kernel)
  · exact atSource 124 420 L24Gluing.term420 (by decide +kernel)
  · exact atSource 125 421 L24Gluing.term421 (by decide +kernel)
  · exact atSource 126 422 L24Gluing.term422 (by decide +kernel)
  · exact atSource 127 423 L24Gluing.term423 (by decide +kernel)
  · exact atSource 128 424 L24Gluing.term424 (by decide +kernel)
  · exact atSource 129 425 L24Gluing.term425 (by decide +kernel)
  · exact atSource 130 426 L24Gluing.term426 (by decide +kernel)
  · exact atSource 131 447 L24Gluing.term447 (by decide +kernel)
  · exact atSource 132 448 L24Gluing.term448 (by decide +kernel)
  · exact atSource 133 449 L24Gluing.term449 (by decide +kernel)
  · exact atSource 134 450 L24Gluing.term450 (by decide +kernel)
  · exact atSource 135 451 L24Gluing.term451 (by decide +kernel)
  · exact atSource 136 452 L24Gluing.term452 (by decide +kernel)
  · exact atSource 137 455 L24Gluing.term455 (by decide +kernel)
  · exact atSource 138 456 L24Gluing.term456 (by decide +kernel)
  · exact atSource 139 457 L24Gluing.term457 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 60 through 79 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 60. -/
theorem vanishes60 (k : Fin 20) : vanishesAt (60 + k.val) := by
  fin_cases k
  · exact atSource 60 230 L24Gluing.term230 (by decide +kernel)
  · exact atSource 61 231 L24Gluing.term231 (by decide +kernel)
  · exact atSource 62 232 L24Gluing.term232 (by decide +kernel)
  · exact atSource 63 272 L24Gluing.term272 (by decide +kernel)
  · exact atSource 64 273 L24Gluing.term273 (by decide +kernel)
  · exact atSource 65 274 L24Gluing.term274 (by decide +kernel)
  · exact atSource 66 275 L24Gluing.term275 (by decide +kernel)
  · exact atSource 67 276 L24Gluing.term276 (by decide +kernel)
  · exact atSource 68 278 L24Gluing.term278 (by decide +kernel)
  · exact atSource 69 279 L24Gluing.term279 (by decide +kernel)
  · exact atSource 70 280 L24Gluing.term280 (by decide +kernel)
  · exact atSource 71 281 L24Gluing.term281 (by decide +kernel)
  · exact atSource 72 282 L24Gluing.term282 (by decide +kernel)
  · exact atSource 73 284 L24Gluing.term284 (by decide +kernel)
  · exact atSource 74 291 L24Gluing.term291 (by decide +kernel)
  · exact atSource 75 292 L24Gluing.term292 (by decide +kernel)
  · exact atSource 76 293 L24Gluing.term293 (by decide +kernel)
  · exact atSource 77 294 L24Gluing.term294 (by decide +kernel)
  · exact atSource 78 295 L24Gluing.term295 (by decide +kernel)
  · exact atSource 79 296 L24Gluing.term296 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

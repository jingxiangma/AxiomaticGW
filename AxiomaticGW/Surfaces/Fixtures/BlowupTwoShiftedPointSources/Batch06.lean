/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 100 through 119 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 100. -/
theorem vanishes100 (k : Fin 20) : vanishesAt (100 + k.val) := by
  fin_cases k
  · exact atSource 100 335 L24Gluing.term335 (by decide +kernel)
  · exact atSource 101 336 L24Gluing.term336 (by decide +kernel)
  · exact atSource 102 337 L24Gluing.term337 (by decide +kernel)
  · exact atSource 103 338 L24Gluing.term338 (by decide +kernel)
  · exact atSource 104 339 L24Gluing.term339 (by decide +kernel)
  · exact atSource 105 361 L24Gluing.term361 (by decide +kernel)
  · exact atSource 106 362 L24Gluing.term362 (by decide +kernel)
  · exact atSource 107 363 L24Gluing.term363 (by decide +kernel)
  · exact atSource 108 364 L24Gluing.term364 (by decide +kernel)
  · exact atSource 109 377 L24Gluing.term377 (by decide +kernel)
  · exact atSource 110 378 L24Gluing.term378 (by decide +kernel)
  · exact atSource 111 379 L24Gluing.term379 (by decide +kernel)
  · exact atSource 112 380 L24Gluing.term380 (by decide +kernel)
  · exact atSource 113 381 L24Gluing.term381 (by decide +kernel)
  · exact atSource 114 382 L24Gluing.term382 (by decide +kernel)
  · exact atSource 115 383 L24Gluing.term383 (by decide +kernel)
  · exact atSource 116 398 L24Gluing.term398 (by decide +kernel)
  · exact atSource 117 399 L24Gluing.term399 (by decide +kernel)
  · exact atSource 118 400 L24Gluing.term400 (by decide +kernel)
  · exact atSource 119 403 L24Gluing.term403 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

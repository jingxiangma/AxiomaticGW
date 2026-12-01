/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 80 through 99 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 80. -/
theorem vanishes80 (k : Fin 20) : vanishesAt (80 + k.val) := by
  fin_cases k
  · exact atSource 80 297 L24Gluing.term297 (by decide +kernel)
  · exact atSource 81 298 L24Gluing.term298 (by decide +kernel)
  · exact atSource 82 299 L24Gluing.term299 (by decide +kernel)
  · exact atSource 83 304 L24Gluing.term304 (by decide +kernel)
  · exact atSource 84 305 L24Gluing.term305 (by decide +kernel)
  · exact atSource 85 306 L24Gluing.term306 (by decide +kernel)
  · exact atSource 86 307 L24Gluing.term307 (by decide +kernel)
  · exact atSource 87 319 L24Gluing.term319 (by decide +kernel)
  · exact atSource 88 320 L24Gluing.term320 (by decide +kernel)
  · exact atSource 89 321 L24Gluing.term321 (by decide +kernel)
  · exact atSource 90 322 L24Gluing.term322 (by decide +kernel)
  · exact atSource 91 323 L24Gluing.term323 (by decide +kernel)
  · exact atSource 92 324 L24Gluing.term324 (by decide +kernel)
  · exact atSource 93 325 L24Gluing.term325 (by decide +kernel)
  · exact atSource 94 329 L24Gluing.term329 (by decide +kernel)
  · exact atSource 95 330 L24Gluing.term330 (by decide +kernel)
  · exact atSource 96 331 L24Gluing.term331 (by decide +kernel)
  · exact atSource 97 332 L24Gluing.term332 (by decide +kernel)
  · exact atSource 98 333 L24Gluing.term333 (by decide +kernel)
  · exact atSource 99 334 L24Gluing.term334 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

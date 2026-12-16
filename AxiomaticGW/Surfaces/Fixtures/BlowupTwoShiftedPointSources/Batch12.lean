/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 220 through 239 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 220. -/
theorem vanishes220 (k : Fin 20) : vanishesAt (220 + k.val) := by
  fin_cases k
  · exact atSource 220 642 L24Gluing.term642 (by decide +kernel)
  · exact atSource 221 643 L24Gluing.term643 (by decide +kernel)
  · exact atSource 222 644 L24Gluing.term644 (by decide +kernel)
  · exact atSource 223 645 L24Gluing.term645 (by decide +kernel)
  · exact atSource 224 658 L24Gluing.term658 (by decide +kernel)
  · exact atSource 225 659 L24Gluing.term659 (by decide +kernel)
  · exact atSource 226 660 L24Gluing.term660 (by decide +kernel)
  · exact atSource 227 661 L24Gluing.term661 (by decide +kernel)
  · exact atSource 228 662 L24Gluing.term662 (by decide +kernel)
  · exact atSource 229 663 L24Gluing.term663 (by decide +kernel)
  · exact atSource 230 664 L24Gluing.term664 (by decide +kernel)
  · exact atSource 231 665 L24Gluing.term665 (by decide +kernel)
  · exact atSource 232 666 L24Gluing.term666 (by decide +kernel)
  · exact atSource 233 667 L24Gluing.term667 (by decide +kernel)
  · exact atSource 234 668 L24Gluing.term668 (by decide +kernel)
  · exact atSource 235 669 L24Gluing.term669 (by decide +kernel)
  · exact atSource 236 670 L24Gluing.term670 (by decide +kernel)
  · exact atSource 237 671 L24Gluing.term671 (by decide +kernel)
  · exact atSource 238 672 L24Gluing.term672 (by decide +kernel)
  · exact atSource 239 673 L24Gluing.term673 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

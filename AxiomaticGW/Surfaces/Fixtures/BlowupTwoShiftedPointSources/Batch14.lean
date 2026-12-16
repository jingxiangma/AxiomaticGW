/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 260 through 279 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 260. -/
theorem vanishes260 (k : Fin 20) : vanishesAt (260 + k.val) := by
  fin_cases k
  · exact atSource 260 735 L24Gluing.term735 (by decide +kernel)
  · exact atSource 261 736 L24Gluing.term736 (by decide +kernel)
  · exact atSource 262 737 L24Gluing.term737 (by decide +kernel)
  · exact atSource 263 738 L24Gluing.term738 (by decide +kernel)
  · exact atSource 264 739 L24Gluing.term739 (by decide +kernel)
  · exact atSource 265 740 L24Gluing.term740 (by decide +kernel)
  · exact atSource 266 743 L24Gluing.term743 (by decide +kernel)
  · exact atSource 267 744 L24Gluing.term744 (by decide +kernel)
  · exact atSource 268 763 L24Gluing.term763 (by decide +kernel)
  · exact atSource 269 764 L24Gluing.term764 (by decide +kernel)
  · exact atSource 270 765 L24Gluing.term765 (by decide +kernel)
  · exact atSource 271 766 L24Gluing.term766 (by decide +kernel)
  · exact atSource 272 767 L24Gluing.term767 (by decide +kernel)
  · exact atSource 273 768 L24Gluing.term768 (by decide +kernel)
  · exact atSource 274 769 L24Gluing.term769 (by decide +kernel)
  · exact atSource 275 770 L24Gluing.term770 (by decide +kernel)
  · exact atSource 276 805 L24Gluing.term805 (by decide +kernel)
  · exact atSource 277 808 L24Gluing.term808 (by decide +kernel)
  · exact atSource 278 809 L24Gluing.term809 (by decide +kernel)
  · exact atSource 279 811 L24Gluing.term811 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

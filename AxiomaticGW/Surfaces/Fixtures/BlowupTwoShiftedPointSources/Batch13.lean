/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 240 through 259 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 240. -/
theorem vanishes240 (k : Fin 20) : vanishesAt (240 + k.val) := by
  fin_cases k
  · exact atSource 240 674 L24Gluing.term674 (by decide +kernel)
  · exact atSource 241 675 L24Gluing.term675 (by decide +kernel)
  · exact atSource 242 676 L24Gluing.term676 (by decide +kernel)
  · exact atSource 243 677 L24Gluing.term677 (by decide +kernel)
  · exact atSource 244 678 L24Gluing.term678 (by decide +kernel)
  · exact atSource 245 679 L24Gluing.term679 (by decide +kernel)
  · exact atSource 246 680 L24Gluing.term680 (by decide +kernel)
  · exact atSource 247 719 L24Gluing.term719 (by decide +kernel)
  · exact atSource 248 720 L24Gluing.term720 (by decide +kernel)
  · exact atSource 249 721 L24Gluing.term721 (by decide +kernel)
  · exact atSource 250 722 L24Gluing.term722 (by decide +kernel)
  · exact atSource 251 723 L24Gluing.term723 (by decide +kernel)
  · exact atSource 252 724 L24Gluing.term724 (by decide +kernel)
  · exact atSource 253 725 L24Gluing.term725 (by decide +kernel)
  · exact atSource 254 726 L24Gluing.term726 (by decide +kernel)
  · exact atSource 255 727 L24Gluing.term727 (by decide +kernel)
  · exact atSource 256 729 L24Gluing.term729 (by decide +kernel)
  · exact atSource 257 730 L24Gluing.term730 (by decide +kernel)
  · exact atSource 258 731 L24Gluing.term731 (by decide +kernel)
  · exact atSource 259 732 L24Gluing.term732 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

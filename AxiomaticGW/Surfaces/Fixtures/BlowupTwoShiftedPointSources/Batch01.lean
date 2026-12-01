/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 0 through 19 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 0. -/
theorem vanishes0 (k : Fin 20) : vanishesAt (0 + k.val) := by
  fin_cases k
  · exact atSource 0 121 L24Gluing.term121 (by decide +kernel)
  · exact atSource 1 122 L24Gluing.term122 (by decide +kernel)
  · exact atSource 2 123 L24Gluing.term123 (by decide +kernel)
  · exact atSource 3 124 L24Gluing.term124 (by decide +kernel)
  · exact atSource 4 125 L24Gluing.term125 (by decide +kernel)
  · exact atSource 5 126 L24Gluing.term126 (by decide +kernel)
  · exact atSource 6 127 L24Gluing.term127 (by decide +kernel)
  · exact atSource 7 128 L24Gluing.term128 (by decide +kernel)
  · exact atSource 8 129 L24Gluing.term129 (by decide +kernel)
  · exact atSource 9 130 L24Gluing.term130 (by decide +kernel)
  · exact atSource 10 131 L24Gluing.term131 (by decide +kernel)
  · exact atSource 11 132 L24Gluing.term132 (by decide +kernel)
  · exact atSource 12 133 L24Gluing.term133 (by decide +kernel)
  · exact atSource 13 134 L24Gluing.term134 (by decide +kernel)
  · exact atSource 14 135 L24Gluing.term135 (by decide +kernel)
  · exact atSource 15 136 L24Gluing.term136 (by decide +kernel)
  · exact atSource 16 137 L24Gluing.term137 (by decide +kernel)
  · exact atSource 17 138 L24Gluing.term138 (by decide +kernel)
  · exact atSource 18 139 L24Gluing.term139 (by decide +kernel)
  · exact atSource 19 170 L24Gluing.term170 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

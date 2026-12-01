/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 20 through 39 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 20. -/
theorem vanishes20 (k : Fin 20) : vanishesAt (20 + k.val) := by
  fin_cases k
  · exact atSource 20 171 L24Gluing.term171 (by decide +kernel)
  · exact atSource 21 172 L24Gluing.term172 (by decide +kernel)
  · exact atSource 22 173 L24Gluing.term173 (by decide +kernel)
  · exact atSource 23 174 L24Gluing.term174 (by decide +kernel)
  · exact atSource 24 175 L24Gluing.term175 (by decide +kernel)
  · exact atSource 25 176 L24Gluing.term176 (by decide +kernel)
  · exact atSource 26 177 L24Gluing.term177 (by decide +kernel)
  · exact atSource 27 178 L24Gluing.term178 (by decide +kernel)
  · exact atSource 28 179 L24Gluing.term179 (by decide +kernel)
  · exact atSource 29 180 L24Gluing.term180 (by decide +kernel)
  · exact atSource 30 181 L24Gluing.term181 (by decide +kernel)
  · exact atSource 31 182 L24Gluing.term182 (by decide +kernel)
  · exact atSource 32 183 L24Gluing.term183 (by decide +kernel)
  · exact atSource 33 184 L24Gluing.term184 (by decide +kernel)
  · exact atSource 34 185 L24Gluing.term185 (by decide +kernel)
  · exact atSource 35 186 L24Gluing.term186 (by decide +kernel)
  · exact atSource 36 187 L24Gluing.term187 (by decide +kernel)
  · exact atSource 37 188 L24Gluing.term188 (by decide +kernel)
  · exact atSource 38 189 L24Gluing.term189 (by decide +kernel)
  · exact atSource 39 190 L24Gluing.term190 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

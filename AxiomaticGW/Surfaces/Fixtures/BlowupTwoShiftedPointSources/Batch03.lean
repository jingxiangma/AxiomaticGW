/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 40 through 59 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 40. -/
theorem vanishes40 (k : Fin 20) : vanishesAt (40 + k.val) := by
  fin_cases k
  · exact atSource 40 191 L24Gluing.term191 (by decide +kernel)
  · exact atSource 41 192 L24Gluing.term192 (by decide +kernel)
  · exact atSource 42 193 L24Gluing.term193 (by decide +kernel)
  · exact atSource 43 194 L24Gluing.term194 (by decide +kernel)
  · exact atSource 44 195 L24Gluing.term195 (by decide +kernel)
  · exact atSource 45 196 L24Gluing.term196 (by decide +kernel)
  · exact atSource 46 197 L24Gluing.term197 (by decide +kernel)
  · exact atSource 47 198 L24Gluing.term198 (by decide +kernel)
  · exact atSource 48 199 L24Gluing.term199 (by decide +kernel)
  · exact atSource 49 200 L24Gluing.term200 (by decide +kernel)
  · exact atSource 50 220 L24Gluing.term220 (by decide +kernel)
  · exact atSource 51 221 L24Gluing.term221 (by decide +kernel)
  · exact atSource 52 222 L24Gluing.term222 (by decide +kernel)
  · exact atSource 53 223 L24Gluing.term223 (by decide +kernel)
  · exact atSource 54 224 L24Gluing.term224 (by decide +kernel)
  · exact atSource 55 225 L24Gluing.term225 (by decide +kernel)
  · exact atSource 56 226 L24Gluing.term226 (by decide +kernel)
  · exact atSource 57 227 L24Gluing.term227 (by decide +kernel)
  · exact atSource 58 228 L24Gluing.term228 (by decide +kernel)
  · exact atSource 59 229 L24Gluing.term229 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

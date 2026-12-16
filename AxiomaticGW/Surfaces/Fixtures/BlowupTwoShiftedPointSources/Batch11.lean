/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # Lower-genus shifted L24 representatives 200 through 219 -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Each position recomputes the signed node contractions and extra-point placements on both classes.
/-- The twenty complete weighted contractions starting at representative 200. -/
theorem vanishes200 (k : Fin 20) : vanishesAt (200 + k.val) := by
  fin_cases k
  · exact atSource 200 602 L24Gluing.term602 (by decide +kernel)
  · exact atSource 201 603 L24Gluing.term603 (by decide +kernel)
  · exact atSource 202 604 L24Gluing.term604 (by decide +kernel)
  · exact atSource 203 605 L24Gluing.term605 (by decide +kernel)
  · exact atSource 204 610 L24Gluing.term610 (by decide +kernel)
  · exact atSource 205 611 L24Gluing.term611 (by decide +kernel)
  · exact atSource 206 612 L24Gluing.term612 (by decide +kernel)
  · exact atSource 207 613 L24Gluing.term613 (by decide +kernel)
  · exact atSource 208 626 L24Gluing.term626 (by decide +kernel)
  · exact atSource 209 627 L24Gluing.term627 (by decide +kernel)
  · exact atSource 210 628 L24Gluing.term628 (by decide +kernel)
  · exact atSource 211 629 L24Gluing.term629 (by decide +kernel)
  · exact atSource 212 630 L24Gluing.term630 (by decide +kernel)
  · exact atSource 213 631 L24Gluing.term631 (by decide +kernel)
  · exact atSource 214 632 L24Gluing.term632 (by decide +kernel)
  · exact atSource 215 633 L24Gluing.term633 (by decide +kernel)
  · exact atSource 216 634 L24Gluing.term634 (by decide +kernel)
  · exact atSource 217 635 L24Gluing.term635 (by decide +kernel)
  · exact atSource 218 636 L24Gluing.term636 (by decide +kernel)
  · exact atSource 219 637 L24Gluing.term637 (by decide +kernel)

end AxiomaticGW.BlowupTwoShiftedPointSources

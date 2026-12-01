/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveTwoMarkingsReplay
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighReplay

/-! # Two primitive descendants with vanishing ordinary value on the strict line -/

namespace AxiomaticGWTest.GKM.PrimitiveDescendantRequests
open AxiomaticGW GKM EquivariantCoefficients

open PrimitiveTwoMarkingsReplay.TwoBlowups in
example : PrimitiveCalibrationPowers.localization .blowupTwo 2 1 4
    ((EquivariantCalibrationReplay.request .blowupTwo).restrictions.col 0)
    ((EquivariantCalibrationReplay.request .blowupTwo).restrictions.col 1) = -x^4 := by
  rw [row6_exact]
  norm_num [row6_value, row6_num, row6_den, map_mul, map_pow, embed_C, embed_X_zero]

open GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2 in
example : GenusTwoPrimitiveHigh.value .blowupTwo 2 1 2 = x^4 / 1152 := by
  calc
    _ = equivariant 1 2 := exact_value 1 2
    _ = _ := by
      norm_num [equivariant, numerators, denominators, map_mul, map_pow, embed_C, embed_X_zero]
      ring

end AxiomaticGWTest.GKM.PrimitiveDescendantRequests

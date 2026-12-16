/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPSeedColumns
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLinePointPairs
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Assembly
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.PointTerminal
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ShiftedDivisorCoefficients

/-! # Two point insertions on twice the strict transform of the line

The two marking orders have the same canonical point state. Its shifted hyperplane row
retains the ruling coefficient −3. The earlier ruling hyperplane state and both
lower-genus constants vanish by their respective complete shifted equations.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePointPairs
open SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (curve)

/-- The original shifted hyperplane equation on the ruling E₁+L has zero value. -/
theorem first_ruling_hyperplane_zero :
    SurfaceGenusTwoBlowupRecursion.values 0 (BlowupTwoRuling.H.state 0) = 0 :=
  BlowupTwoRuling.H.first_value_eq_constant.trans BlowupTwoShiftedPointSources.constants_zero.2

/-- Both placements of the single cotangent power on two points of the first ruling vanish. -/
theorem first_ruling_point_point_zero (raisedFirst : Bool) :
    queryValue? 0 (BlowupTwoRulingInterior.request 0 .point .point raisedFirst) = some 0 := by
  rw [BlowupTwoRulingInterior.point_point]
  exact congrArg some ((BlowupTwoRuling.BP.dependencies 0).1.trans first_ruling_hyperplane_zero)

/-- The canonical point descendant of 2L derived from the two original hyperplane pivots. -/
theorem point_value_zero : SurfaceGenusTwoBlowupRecursion.values 0 (curve, .point) = 0 := by
  change BlowupTwoDoubleLineBP.actual (curve, .point) = 0
  have hr : BlowupTwoDoubleLineBP.actual
      (BlowupTwoDoubleLineBP.Shifted.ruling, .hyperplane) = 0 := by
    have he : BlowupTwoDoubleLineBP.Shifted.ruling = BlowupTwoRuling.curve 0 := by
      funext i
      fin_cases i <;> decide +kernel
    rw [he]
    exact first_ruling_hyperplane_zero
  rw [BlowupTwoDoubleLineBP.Shifted.point_eq_lower_ruling,
    BlowupTwoShiftedPointSources.constants_zero.1, hr, mul_zero, sub_zero, zero_div]

/-- Both ordered pairs, with the cotangent power on either point, reconstruct to zero. -/
theorem point_point_zero (j : Fin 2) :
    queryValue? 0 (⟨2, curve, [⟨.point, j.val⟩, ⟨.point, 1 - j.val⟩]⟩ : SurfaceQuery X) =
      some 0 := by
  rw [point_point, point_value_zero]

end AxiomaticGW.BlowupTwoDoubleLinePointPairs

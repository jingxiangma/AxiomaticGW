/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoPositivePlaneEnergyTwoPairs
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.BPValues
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.PointTerminal

/-! # The two ordered point–point descendants at each ruling

Their original mixed evaluations reduce to the hyperplane pivot on the same curve.
The archived comparison coefficient is zero in each of these four cases.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients
open BlowupTwoRuling (curve)

/-- Native index of the point–point row, with a cotangent power at the indicated marking. -/
def rulingPointPairIndex (i : Fin 2) (raisedFirst : Bool) : Fin 300 :=
  if raisedFirst then ![299, 199] i else ![298, 198] i

private theorem pointPairBinding : ∀ (i : Fin 2) (raisedFirst : Bool),
    let n := rulingPointPairIndex i raisedFirst
    requests n = BlowupTwoRulingInterior.request i .point .point raisedFirst ∧ values n = 0 := by
  decide +kernel

/-- The reported value is reconstructed precisely when the ruling hyperplane pivot vanishes. -/
theorem ruling_point_pair_iff (i : Fin 2) (raisedFirst : Bool) :
    let n := rulingPointPairIndex i raisedFirst
    queryValue? 0 (requests n) = some (values n) ↔
      BlowupTwoRuling.BP.actual (curve i, .hyperplane) = 0 := by
  obtain ⟨hq, hv⟩ := pointPairBinding i raisedFirst
  simp only [hq, hv, BlowupTwoRulingInterior.point_point, Option.some.injEq]
  rw [← (BlowupTwoRuling.BP.dependencies i).1]

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs

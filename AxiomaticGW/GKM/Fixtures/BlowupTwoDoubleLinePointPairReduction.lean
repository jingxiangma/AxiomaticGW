/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoDoubleLinePointPairReplay
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPSeedColumns

/-! # The shifted-pivot criterion for the two point–point requests in class 2L -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoDoubleLinePairs
open SurfaceGenusTwoBlowupDescendants BlowupTwoDoubleLineBP

/-- Indices 98 and 99 carry the two ordered point insertions and a zero native value. -/
theorem point_point_binding (j : Fin 2) :
    (requests (Fin.natAdd 98 j), values (Fin.natAdd 98 j)) =
      (⟨2, BlowupTwoDoubleLine.curve, [⟨.point, j.val⟩, ⟨.point, 1 - j.val⟩]⟩, 0) := by
  revert j
  decide +kernel

/-- Either order agrees with its archived coefficient exactly when the shifted constant
equals three times the hyperplane pivot on the ruling E₁+L. -/
theorem point_point_iff (j : Fin 2) :
    let i := Fin.natAdd 98 j
    queryValue? 0 (requests i) = some (values i) ↔
      (∑ k ∈ ShiftedLower.remaining, ShiftedLower.weighted k) =
        3 * actual (Shifted.ruling, .hyperplane) := by
  obtain ⟨hq, hv⟩ := Prod.mk.inj (point_point_binding j)
  simp only [hq, hv, BlowupTwoDoubleLinePointPairs.point_point, Option.some.injEq]
  change actual (BlowupTwoDoubleLine.curve, .point) = 0 ↔ _
  rw [Shifted.point_eq_lower_ruling]
  constructor <;> intro h <;> linarith

end AxiomaticGW.GKM.BlowupTwoDoubleLinePairs

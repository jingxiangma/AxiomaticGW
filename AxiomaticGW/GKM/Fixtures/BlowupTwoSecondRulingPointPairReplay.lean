/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoRulingPointPairReplay
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondPointPoint
public import AxiomaticGW.Surfaces.GenusTwoBlowupUnitPairs

/-! # The two ordered genus-two point pairs on the second ruling E₂ + L -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients

/-- Native rows with precisely one cotangent power distributed between the two points. -/
def secondRulingPointPoints : Finset (Fin 300) := {198, 199}

/-- The full effective class, ordered markings and reported constant in each native row. -/
theorem second_ruling_point_point_binding : ∀ b : Bool,
    let n := rulingPointPairIndex 1 b
    n = (if b then 199 else 198) ∧
      requests n = ⟨2, ![0, 1, 1], [⟨.point, if b then 1 else 0⟩,
        ⟨.point, if b then 0 else 1⟩]⟩ ∧ values n = 0 := by
  decide +kernel

/-- Reconstruct both orders from the same shifted H pivot in the original recurrence. -/
theorem second_ruling_point_point_accepted {n : Fin 300} (hn : n ∈ secondRulingPointPoints) :
    CheckedDescendant 0 (requests n) (values n) := by
  have h (b : Bool) : let i := rulingPointPairIndex 1 b
      CheckedDescendant 0 (requests i) (values i) :=
    .mixed ((ruling_point_pair_iff 1 b).mpr BlowupTwoRuling.H.second_ruling_hyperplane_zero)
  simp only [secondRulingPointPoints, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact h false
  · exact h true

/-- Each reconstructed value agrees with the native field element and its specialization. -/
theorem second_ruling_point_point_certified {n : Fin 300} (hn : n ∈ secondRulingPointPoints) :
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  ⟨second_ruling_point_point_accepted hn, equivariant_eq_ordinary n, specializes n⟩

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs

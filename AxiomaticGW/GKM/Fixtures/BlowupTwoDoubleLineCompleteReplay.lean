/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoDoubleLineInteriorReplay
public import AxiomaticGW.GKM.Fixtures.BlowupTwoDoubleLinePointPairReduction
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLinePointPoint

/-! # Original reconstruction and native field comparison on all hundred ordered 2L pairs -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoDoubleLinePairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients

/-- The two remaining point–point rows agree with both native coefficient comparisons. -/
theorem point_point_certified (j : Fin 2) :
    let i := Fin.natAdd 98 j
    CheckedDescendant 0 (requests i) (values i) ∧ equivariant i = (values i : Coefficient) ∧
      Specializes (equivariant i) (values i) := by
  refine ⟨.mixed ?_, BlowupTwoPositivePlaneEnergyTwoPairs.equivariant_eq_ordinary _,
    BlowupTwoPositivePlaneEnergyTwoPairs.specializes _⟩
  apply (congrArg (fun p ↦ queryValue? 0 p.1 = some p.2) (point_point_binding j)).mpr
  exact BlowupTwoDoubleLinePointPairs.point_point_zero j

/-- All hundred ordered two-marked requests on twice the strict line are reconstructed. -/
theorem all_certified (i : Fin 100) :
    CheckedDescendant 0 (requests i) (values i) ∧ equivariant i = (values i : Coefficient) ∧
      Specializes (equivariant i) (values i) := by
  by_cases h : i ∈ ({98, 99} : Finset (Fin 100))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact point_point_certified 0
    · exact point_point_certified 1
  · exact certified h

end AxiomaticGW.GKM.BlowupTwoDoubleLinePairs

namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients

/-- The two point orders on each of 2L and the first ruling E₁+L in the native pair frame. -/
def shiftedPointPoints : Finset (Fin 300) := {98, 99, 298, 299}

private theorem ruling_binding : ∀ b : Bool,
    let i : Fin 300 := if b then 299 else 298
    (requests i, values i) = (BlowupTwoRulingInterior.request 0 .point .point b, 0) := by
  decide +kernel

/-- Original reconstruction on the same four ordered requests as the archived fractions. -/
theorem shifted_point_point_accepted {n : Fin 300} (hn : n ∈ shiftedPointPoints) :
    CheckedDescendant 0 (requests n) (values n) := by
  have ruling (b : Bool) : let i : Fin 300 := if b then 299 else 298
      CheckedDescendant 0 (requests i) (values i) := by
    apply (congrArg (fun p ↦ CheckedDescendant 0 p.1 p.2) (ruling_binding b)).mpr
    exact .mixed (BlowupTwoDoubleLinePointPairs.first_ruling_point_point_zero b)
  simp only [shiftedPointPoints, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact (BlowupTwoDoubleLinePairs.point_point_certified 0).1
  · exact (BlowupTwoDoubleLinePairs.point_point_certified 1).1
  · exact ruling false
  · exact ruling true

/-- The four original query results agree with both the field value and its specialization. -/
theorem shifted_point_point_certified {n : Fin 300} (hn : n ∈ shiftedPointPoints) :
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  ⟨shifted_point_point_accepted hn, equivariant_eq_ordinary n, specializes n⟩

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs

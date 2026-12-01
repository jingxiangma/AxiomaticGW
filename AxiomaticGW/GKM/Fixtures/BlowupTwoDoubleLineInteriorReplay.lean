/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoDoubleLinePointPairReplay
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineInterior

/-! # Native comparison for the point-free positive pairs of 2L -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoDoubleLinePairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients

/-- The original independent reconstruction and the report use the same order and coefficients. -/
theorem interior_binding : ∀ j : Fin 32,
    let i := BlowupTwoMixedExceptionalInteriorPairs.index j
    (requests i, values i) =
      (BlowupTwoDoubleLineInterior.requests j, BlowupTwoDoubleLineInterior.values j) := by
  decide +kernel

/-- Ordered point-free descendants of 2L, including both positive cotangent powers. -/
theorem interior_certified (j : Fin 32) :
    let i := BlowupTwoMixedExceptionalInteriorPairs.index j
    queryValue? 0 (requests i) = some (values i) ∧ equivariant i = (values i : Coefficient) ∧
      Specializes (equivariant i) (values i) := by
  refine ⟨?_, BlowupTwoPositivePlaneEnergyTwoPairs.equivariant_eq_ordinary _,
    BlowupTwoPositivePlaneEnergyTwoPairs.specializes _⟩
  apply (congrArg (fun p ↦ queryValue? 0 p.1 = some p.2) (interior_binding j)).mpr
  exact BlowupTwoDoubleLineInterior.accepted j

/-- Exactly the two point/point rows are outside the marked and interior evaluations. -/
theorem covered_complement :
    (markedRows ∪ Finset.univ.image (fun p : Fin 8 × Bool ↦ pointIndex p.1 p.2) ∪
      Finset.univ.image BlowupTwoMixedExceptionalInteriorPairs.index)ᶜ = {98, 99} := by
  decide +kernel

/-- Every ordered row except the two point/point cases carries an original checked reconstruction
together with the two native coefficient comparisons. -/
theorem certified {i : Fin 100} (hi : i ∉ ({98, 99} : Finset (Fin 100))) :
    CheckedDescendant 0 (requests i) (values i) ∧ equivariant i = (values i : Coefficient) ∧
      Specializes (equivariant i) (values i) := by
  rw [← covered_complement, Finset.mem_compl, not_not] at hi
  rcases Finset.mem_union.mp hi with hmp | hin
  · rcases Finset.mem_union.mp hmp with hm | hp
    · exact marked_certified hm
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨.mixed (point_certified p.1 p.2).1, (point_certified p.1 p.2).2⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hin
    exact ⟨.mixed (interior_certified j).1, (interior_certified j).2⟩

end AxiomaticGW.GKM.BlowupTwoDoubleLinePairs

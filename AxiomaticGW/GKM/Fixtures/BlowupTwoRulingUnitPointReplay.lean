/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoRulingDivisorPointReplay
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.UnitPoint

/-! # Equivariant comparison for the eight interior unit–point ruling descendants -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients
open BlowupTwoRulingInterior.UnitPoint (query value)

/-- The two marked profiles, both original orders and both absolute curve classes. -/
def rulingUnitPointIndex (i : Fin 2) (raisedUnit raisedFirst : Bool) : Fin 300 :=
  match raisedUnit, raisedFirst with
  | false, false => ![223, 123] i
  | false, true => ![286, 186] i
  | true, false => ![285, 185] i
  | true, true => ![224, 124] i

private theorem ruling_unit_point_binding : ∀ (i : Fin 2) (u f : Bool),
    let n := rulingUnitPointIndex i u f
    (requests n, values n) = (query i u f, value u) := by decide +kernel

/-- Original mixed reconstruction at the native query, including its exact field comparison. -/
theorem ruling_unit_point_certified (i : Fin 2) (u f : Bool) :
    let n := rulingUnitPointIndex i u f
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) := by
  refine ⟨?_, equivariant_eq_ordinary _, specializes _⟩
  apply (congrArg (fun p ↦ CheckedDescendant 0 p.1 p.2) (ruling_unit_point_binding i u f)).mpr
  exact .mixed (BlowupTwoRulingInterior.UnitPoint.accepted i u f)

/-- All eight ordered native row indices. -/
def rulingUnitPoints : Finset (Fin 300) :=
  Finset.univ.image fun t : Fin 2 × Bool × Bool ↦ rulingUnitPointIndex t.1 t.2.1 t.2.2

/-- Each row is distinct and supplements the previously checked marked and divisor–point frame. -/
theorem ruling_unit_point_counts : rulingUnitPoints.card = 8 ∧
    Disjoint rulingUnitPoints (verifiedRows ∪ rulingDivisorPoints) := by decide +kernel

/-- Replay directly from an arbitrary request index in the unit–point frame. -/
theorem ruling_unit_point_accepted {n : Fin 300} (h : n ∈ rulingUnitPoints) :
    CheckedDescendant 0 (requests n) (values n) := by
  obtain ⟨⟨i,u,f⟩, _, rfl⟩ := Finset.mem_image.mp h
  exact (ruling_unit_point_certified i u f).1

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs

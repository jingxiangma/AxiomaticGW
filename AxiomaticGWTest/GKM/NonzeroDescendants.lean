/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoOneMarkingClaims
public import AxiomaticGW.Surfaces.Fixtures.GenusTwoPlaneLine
public import AxiomaticGW.Surfaces.PlaneGenusTwoQueryCertificate
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1ExceptionalOneMarkingValues
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoExceptionalOneMarking

/-! # Three nonzero genus-two descendant comparisons

The only GKM import supplies the archived questions and scalars. The plane
evaluation uses the checked line table. Both blowups use the cotangent
square and the signed ancestor-to-descendant transfer. These are scalar
comparisons with the reconstruction algorithms. Their geometric interpretation
retains the hypotheses of the respective surface soundness theorems.
-/

@[expose] public section
namespace AxiomaticGWTest.GKM.NonzeroDescendants

open AxiomaticGW BelorousskiPandharipande
open AxiomaticGW.GKM.GenusTwoOneMarking
open SurfaceGenusTwoBlowupDescendants (queryValue?)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
-- Evaluate directly from the accepted table without a localized answer as input.
private theorem plane_line :
    planeQueryValue? ⟨2, ![1], [⟨.point, 3⟩]⟩ = some (-1 / 240) := by
  rw [← planeQueryValueWith?_eq 1 GenusTwoPlaneLine.values GenusTwoPlaneLine.accepted _ (by decide)]
  decide +kernel

/-- The plane line with a third descendant of the point. -/
theorem plane :
    Plane.requests 2 = ⟨2, ![1], [⟨.point, 3⟩]⟩ ∧
    Plane.values 2 = -1 / 240 ∧ Plane.values 2 ≠ 0 ∧
    (Plane.requests 2).GeometricDomain ∧ (Plane.requests 2).DimensionCompatible ∧
    planeQueryValue? (Plane.requests 2) = some (Plane.values 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, plane_line⟩ <;> decide +kernel

/-- On the first blowup the exceptional curve is the first Mori generator. -/
theorem oneBlowup :
    OneBlowup.requests 0 = ⟨2, ![1, 0], [⟨.unit, 3⟩]⟩ ∧
    OneBlowup.values 0 = 13 / 2880 ∧ OneBlowup.values 0 ≠ 0 ∧
    (OneBlowup.requests 0).GeometricDomain ∧ (OneBlowup.requests 0).DimensionCompatible ∧
    queryValue? 0 (OneBlowup.requests 0) = some (OneBlowup.values 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, BlowupF1ExceptionalOneMarkingValues.accepted 0⟩ <;> decide +kernel

/-- On the second blowup the full coordinate vector singles out the first
exceptional curve, even though the two unit descendants coincide. -/
theorem twoBlowups :
    TwoBlowups.requests 0 = ⟨2, ![1, 0, 0], [⟨.unit, 3⟩]⟩ ∧
    TwoBlowups.values 0 = 13 / 2880 ∧ TwoBlowups.values 0 ≠ 0 ∧
    (TwoBlowups.requests 0).GeometricDomain ∧ (TwoBlowups.requests 0).DimensionCompatible ∧
    queryValue? 0 (TwoBlowups.requests 0) = some (TwoBlowups.values 0) := by
  have hq : TwoBlowups.requests 0 = BlowupTwoExceptionalOneMarking.request 0 0 := by decide +kernel
  have hv : TwoBlowups.values 0 = BlowupTwoExceptionalOneMarking.values 0 0 := by decide +kernel
  rw [hq, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, BlowupTwoExceptionalOneMarking.accepted 0 0⟩ <;> decide +kernel

end AxiomaticGWTest.GKM.NonzeroDescendants

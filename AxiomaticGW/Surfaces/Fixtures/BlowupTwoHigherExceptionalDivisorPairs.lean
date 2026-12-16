/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.GenusTwoBlowupUnitPairs
public import AxiomaticGW.Surfaces.GenusTwoFewMarkings

/-! # Divisor descendants on the exceptional locus of the two-point blowup

The hyperplane has zero intersection with every exceptional curve. On a multiple of a
single exceptional curve the other exceptional divisor also has zero intersection.
The remaining divisor-equation term is a point descendant supported on the exceptional image.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoHigherExceptionalDivisorPairs
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants

/-- Exceptional multiplicities and the divisor used at both markings. -/
def entries : Fin 13 → ℕ × ℕ × SurfaceBasisLabel .blowupTwo :=
  ![(0, 3, .hyperplane), (1, 2, .hyperplane), (2, 1, .hyperplane), (3, 0, .hyperplane),
    (0, 4, .hyperplane), (1, 3, .hyperplane), (2, 2, .hyperplane), (3, 1, .hyperplane),
    (4, 0, .hyperplane), (3, 0, .exceptional 1), (0, 3, .exceptional 0),
    (4, 0, .exceptional 1), (0, 4, .exceptional 0)]

/-- Place the primary divisor first for `false` and last for `true`. -/
def request (j : Fin 13 × Bool) : SurfaceQuery .blowupTwo :=
  let (a, b, D) := entries j.1
  let primary : SurfaceInsertion .blowupTwo := ⟨D, 0⟩
  let descendant : SurfaceInsertion .blowupTwo := ⟨D, a + b + 1⟩
  ⟨2, ![a, b, 0], if j.2 then [descendant, primary] else [primary, descendant]⟩

/-- The fixed requests meet the benchmark dimension and the original divisor reduction. -/
theorem frame (j : Fin 13 × Bool) :
    FewMarkingQuery (request j) ∧ exceptionalDivisorPair? (request j) = some 0 := by
  revert j
  unfold FewMarkingQuery
  decide +kernel

/-- The checked ordinary value for each ordered curve and insertion pair. -/
theorem accepted (j : Fin 13 × Bool) : CheckedDescendant 0 (request j) 0 :=
  .exceptionalDivisor (frame j).2

/-- Both marking orders give 26 distinct requests in genus two. -/
theorem card_requests : (Finset.univ.image request).card = 26 := by decide +kernel

end AxiomaticGW.BlowupTwoHigherExceptionalDivisorPairs

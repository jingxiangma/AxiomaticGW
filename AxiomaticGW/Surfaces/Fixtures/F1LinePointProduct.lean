/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1PlaneLineL24Replay
public import AxiomaticGW.Surfaces.Fixtures.CertifiedComponentLayers
public import AxiomaticGW.Surfaces.GenusTwoPairTerms
public import AxiomaticGW.Surfaces.GenusTwoBlowupUnitPairs
public import AxiomaticGW.Surfaces.GenusTwoAncestorCertificate
public import AxiomaticGW.Surfaces.Fixtures.GenusTwoPositiveSquareComponents

/-! # Two first point descendants on the first blowup in class H

The product relation has 25 original signed sources. Both marking occurrences
produce positive tails. All six proper terms are retained before evaluating
the three distinct proper ancestors with the known low-power normalization.
-/

@[expose] public section
namespace AxiomaticGW.F1LinePointProduct
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoPositiveDivisorPairs
open SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X line)
open BlowupF1FiberHReduction (boundary)

/-- The two copies of the marked point have the same cotangent power. -/
def request : SurfaceQuery X := ⟨2, line, [⟨.point, 1⟩, ⟨.point, 1⟩]⟩

private abbrev low := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith boundary

private def key : Fin 4 → SurfaceAncestorKey X :=
  ![pairKey line ⟨.point, 1⟩ ⟨.point, 1⟩,
    pairKey ![1, 0] ⟨.hyperplane, 0⟩ ⟨.point, 1⟩,
    pairKey ![1, 0] ⟨.exceptional 0, 0⟩ ⟨.point, 1⟩,
    pairKey 0 ⟨.unit, 0⟩ ⟨.point, 1⟩]

private def row : List (ℚ × Fin 4) :=
  [(1, 0), (1, 1), (-1, 2), (1, 3), (1, 1), (-1, 2), (1, 3)]

set_option maxRecDepth 65536

private theorem transfer :
    pairMixed line ⟨.point, 1⟩ ⟨.point, 1⟩ = pairExpression key row := by
  decide +kernel

private def part (g : Fin 25) : ℚ :=
  productGraph ((CertifiedComponents.bounded X).vertex low) line (fun _ ↦ .point) g

private def parts : Fin 25 → ℚ :=
  ![-1/320, -161/8640, -161/8640, 5/108, 0, 0, 0, 0, 0, 0, 0, 13/1920, 0,
    -7/432, 67/8640, 67/8640, 0, 0, 0, 0, 0, 0, 0, -37/5760, 1/720]

set_option maxHeartbeats 6000000 in
-- Retain all marked curve splittings and both inverse-metric node labels.
private theorem parts_checked (g : Fin 25) : part g = parts g := by
  fin_cases g <;> decide +kernel

private theorem leading : ancestorValueWith boundary (key 0) = 1 / 144 := by
  have h := ancestorValue_twoMarking_product low (key 0) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ ↦ .point)
    (by decide +kernel) (by decide +kernel)
  rw [← vertex_eq, ← component_eq, ← (CertifiedComponents.bounded X).vertex_eq] at h
  change ancestorValueWith boundary (key 0) = ∑ i, part i at h
  rw [h]
  simp only [parts_checked]
  decide +kernel

private theorem proper (i : Fin 3) : ancestorValueWith boundary (key i.succ) = 0 := by
  change SurfaceGenusTwo.ancestorValue low (key i.succ) = 0
  rw [ancestorValue_low low _ (by fin_cases i <;> rfl) (by fin_cases i <;> decide +kernel)]
  fin_cases i <;> decide +kernel

/-- The original mixed reconstruction at the two ordered point occurrences. -/
theorem accepted : CheckedDescendant 0 request (1 / 144) := by
  apply CheckedDescendant.mixed
  rw [← queryValueWith?_eq_of_table 0 3 boundary
    (fun s hs ↦ (F1PlaneLine.values_eq s hs).symm) request (by decide +kernel),
    request, queryValueWith?_pair, transfer, eval_pairExpression]
  have h1 : ancestorValueWith boundary (key 1) = 0 := proper 0
  have h2 : ancestorValueWith boundary (key 2) = 0 := proper 1
  have h3 : ancestorValueWith boundary (key 3) = 0 := proper 2
  simp only [row, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    leading, h1, h2, h3, mul_zero, one_mul, add_zero]

end AxiomaticGW.F1LinePointProduct

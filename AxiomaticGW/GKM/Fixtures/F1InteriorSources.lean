/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorTransfer
public import AxiomaticGW.Surfaces.Fixtures.F1PlaneLineL24Replay
public import AxiomaticGW.Surfaces.GenusTwoPulledSquare

/-! # Independent graph sources for the leading F₁ interior ancestors

The product at H with two copies of τ₁(point) uses its 25 original graphs.
Each other leading key uses the 11 sources of the pulled square. Only
positive-tail terms require a separate ancestor table. Their energy is
at most three, so the existing 24-state canonical calculation suffices
for the terminal equations of that table.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoPositiveDivisorPairs
open SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X line)
open BlowupF1FiberHReduction (boundary)
open BlowupF1FiberOneMarking (labels)

/-- Low-power normalization with the verified canonical table through energy three. -/
abbrev terminal := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith boundary

/-- The unmodified blowup ancestor evaluator, used outside every checked window. -/
abbrev ordinary := SurfaceGenusTwoBlowupDescendants.ancestorValue (X := X) 0

theorem small_eq (q : SurfaceAncestorKey X) (hg : q.genus = 2)
    (he : X.effective.energy q.beta ≤ 3) :
    SurfaceGenusTwo.ancestorValue terminal q = ordinary q :=
  ancestorValueWith_eq_of_table 0 3 boundary
    (fun s hs ↦ (F1PlaneLine.values_eq s hs).symm) q hg he

/-- Every correction after the first positive cut can use the energy-three table. -/
theorem proper_eq (i : Fin 239) {q : SurfaceAncestorKey X} (hq : q ∈ properKeys i) :
    SurfaceGenusTwo.ancestorValue terminal q = ordinary q := by
  obtain ⟨⟨x, y, hxy⟩, _, he⟩ := properKeys_support i hq
  have hm : requests i ∈ Finset.univ.image requests :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [coverage] at hm
  have hq' := (mem_fewMarkingQueries_iff _).mp (Finset.mem_sdiff.mp hm).1
  have hc : X.effective.energy (curve i) ≤ 4 := hq'.2.2.1
  exact small_eq q (congrArg SurfaceAncestorKey.genus hxy) (by omega)

def attachedKey (b : Fin 5) (j : Fin 4) : SurfaceAncestorKey X :=
  let curves : Fin 5 → X.Curve :=
    ![F1EnergyFourSingleton.beta false, line, F1EnergyFourSingleton.beta true,
      F1HigherExceptionalHyperplane.beta false, F1HigherExceptionalHyperplane.beta true]
  let powers : Fin 5 → ℕ := ![6, 5, 6, 5, 6]
  oneMarkingKey (curves b) (labels j) (powers b - (labels j).codimension)

def attached : Fin 5 → Fin 4 → ℚ :=
  ![F1EnergyFourSingleton.leading false, F1LineSingleton.leading,
    F1EnergyFourSingleton.leading true,
    ![F1HigherExceptional.leading false 0, 0, F1HigherExceptional.leading false 1,
      F1HigherExceptional.leading false 2],
    ![F1HigherExceptional.leading true 0, 0, F1HigherExceptional.leading true 1,
      F1HigherExceptional.leading true 2]]

private theorem attached_eq (b : Fin 5) (j : Fin 4) :
    ordinary (attachedKey b j) = attached b j := by
  let v := SurfaceGenusTwoBlowupLowPsi.ancestorValue (X := X) 0
  fin_cases b
  · exact (F1EnergyFourSingleton.leading_eq v false j).trans (F1EnergyFourSingleton.square false j)
  · exact (F1LineSingleton.leading_eq v j).trans (F1LineSingleton.square j)
  · exact (F1EnergyFourSingleton.leading_eq v true j).trans (F1EnergyFourSingleton.square true j)
  · fin_cases j
    · exact F1HigherExceptional.main_ancestors v false 0
    · exact F1HigherExceptionalHyperplane.main_zero v false
    · exact F1HigherExceptional.main_ancestors v false 1
    · exact F1HigherExceptional.main_ancestors v false 2
  · fin_cases j
    · exact F1HigherExceptional.main_ancestors v true 0
    · exact F1HigherExceptionalHyperplane.main_zero v true
    · exact F1HigherExceptional.main_ancestors v true 1
    · exact F1HigherExceptional.main_ancestors v true 2

/-- Reuse the 20 already proved full-class singleton ancestors at attaching flags. -/
def atVertex (q : SurfaceAncestorKey X) : ℚ :=
  match ((List.finRange 5).product (List.finRange 4)).find?
      (fun p ↦ decide (attachedKey p.1 p.2 = q)) with
  | some p => attached p.1 p.2
  | none => if q.genus = 2 ∧ X.effective.energy q.beta ≤ 3 then
      SurfaceGenusTwo.ancestorValue terminal q else ordinary q

theorem atVertex_eq (q : SurfaceAncestorKey X) : atVertex q = ordinary q := by
  unfold atVertex
  cases h : List.find? _ _ with
  | none =>
    change (if q.genus = 2 ∧ X.effective.energy q.beta ≤ 3 then
      SurfaceGenusTwo.ancestorValue terminal q else ordinary q) = ordinary q
    split_ifs with hq
    · exact small_eq q hq.1 hq.2
    · rfl
  | some p =>
    have hq : attachedKey p.1 p.2 = q :=
      of_decide_eq_true (List.find?_some (p := fun b : Fin 5 × Fin 4 ↦
        decide (attachedKey b.1 b.2 = q)) h)
    exact hq ▸ (attached_eq p.1 p.2).symm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
-- Inspect the distinguished square marking at each of the 238 remaining indices.
/-- Only index 110 has no square in the original marked ancestor. -/
theorem square_frame (i : Fin 239) (hi : i ≠ 110) :
    1 < (leading i).totalPsi ∧ (squareMarks (leading i)).Nonempty := by
  revert i
  decide +kernel

/-- Each signed source uses the distinguished marking selected by the ancestor evaluator. -/
def squarePart (c : CertifiedComponents X) (i : Fin 239) (hi : i ≠ 110) (g : Fin 11) : ℚ :=
  let q := leading i
  let hs := (square_frame i hi).2
  pulledSquarePart (c.vertex atVertex) (q.orderedInsertions.length - 1) q.beta
    (squareLowerPowers q hs) (q.orderedLabels ∘ squareFrame q hs) g

/-- Complete pulled square, including the leading rational-tail correction. -/
theorem square_sum (c : CertifiedComponents X) (i : Fin 239) (hi : i ≠ 110) :
    ordinary (leading i) = ∑ g, squarePart c i hi g := by
  let v := SurfaceGenusTwoBlowupLowPsi.ancestorValue (X := X) 0
  have h := ancestorValue_pulledSquare v (leading i) rfl
    (square_frame i hi).1 (square_frame i hi).2
  rw [← vertex_eq, pulledSquare_eq_parts, ← component_eq, ← c.vertex_eq] at h
  simp only [squarePart, funext atVertex_eq]
  exact h

/-- The remaining product retains both identical point markings and all 25 signed graphs. -/
def pointPart (c : CertifiedComponents X) (g : Fin 25) : ℚ :=
  productGraph (c.vertex terminal) line (fun _ ↦ .point) g

theorem point_sum (c : CertifiedComponents X) :
    ordinary (leading 110) = ∑ g, pointPart c g := by
  rw [← small_eq (leading 110) rfl (by decide +kernel)]
  have h := ancestorValue_twoMarking_product terminal (leading 110) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ ↦ .point)
    (by decide +kernel) (by decide +kernel)
  rw [← vertex_eq, ← component_eq, ← c.vertex_eq] at h
  exact h

/-- A single graph calculation serves both orders. The correction retains the original order. -/
theorem accepted_from_parts (c : CertifiedComponents X) (i r : Fin 239)
    (hr : leading i = leading r) (z : ℚ)
    (hp : r = 110 → (∑ g, pointPart c g) = z)
    (hs : ∀ h : r ≠ 110, (∑ g, squarePart c r h g) = z)
    (Q : Finset (SurfaceAncestorKey X)) (v : SurfaceAncestorKey X → ℚ)
    (hcheck : checkAncestorValues terminal Q v = true) (htails : properKeys i ⊆ Q) :
    CheckedDescendant 0 (requests i) (z + RationalTerms.eval v (properTails i)) := by
  have hm : queryValue? 0 (requests i) =
      some (RationalTerms.eval ordinary (pairMixed (curve i) (first i) (second i))) :=
    queryValueWith?_pair (X := X) F1PlaneLine.value (curve i) (first i) (second i)
  have hl : ordinary (leading i) = z := by
    rw [hr]
    by_cases h : r = 110
    · rw [h, point_sum c, hp h]
    · exact (square_sum c r h).trans (hs h)
  have ht : RationalTerms.eval ordinary (properTails i) =
      RationalTerms.eval v (properTails i) := by
    apply RationalTerms.eval_congr
    intro t ht q hq
    have h : q ∈ properKeys i :=
      Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr ⟨t, ht, hq⟩)
    exact (proper_eq i h).symm.trans
      (checkAncestorValues_sound terminal Q v hcheck q (htails h)).symm
  apply CheckedDescendant.mixed
  rw [hm, transfer, RationalTerms.eval_add, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, map_one, one_mul, hl, ht]

end AxiomaticGW.GKM.F1Interior

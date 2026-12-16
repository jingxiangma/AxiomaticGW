/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupPositivePlaneEnergyTwoBenchmark
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoHigherExceptionalDivisorPairs
public import AxiomaticGW.Surfaces.GenusTwoFewMarkingCounts

/-! # Higher exceptional divisor pairs in the two-point blowup benchmark -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupHigherExceptionalDivisorBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants BlowupTwoHigherExceptionalDivisorPairs

/-- Adjoin the higher exceptional divisor pairs to the previous 1,267 requests. -/
def covered := BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups ∪ Finset.univ.image request

set_option maxRecDepth 8192 in
-- Kernel reduction tests the disjointness of the finite exceptional frames.
/-- The 26 requests lie outside every preceding exceptional and positive-plane slice. -/
theorem disjoint :
    Disjoint BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups (Finset.univ.image request) := by
  apply Finset.disjoint_left.mpr
  intro q hq hn
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨he, hpt, hclass, hdiv⟩ := (by decide +kernel : ∀ j : Fin 13 × Bool,
    let q := request j
    2 < SurfaceTarget.blowupTwo.effective.energy q.beta ∧
      exceptionalPointQueryValue? q ≠ some 0 ∧ q.beta ≠ ![1, 1, 0] ∧
      zeroDivisorPair? q ≠ some 0) j
  exact BlowupDoubleExceptionalBenchmark.not_mem_previous ⟨by omega, hpt, hclass, hdiv⟩
    (BlowupPositivePlaneEnergyTwoBenchmark.mem_base_of_energy_gt_two he hq)

/-- Exactly 1,293 distinct ordered two-point-blowup benchmark requests have these witnesses. -/
theorem card_covered : covered.card = 1293 := by
  rw [covered, Finset.card_union_of_disjoint disjoint,
    BlowupPositivePlaneEnergyTwoBenchmark.card_twoBlowups, card_requests]

set_option maxRecDepth 8192 in
-- Unfolding membership traverses the previous benchmark unions.
/-- Each counted request carries a witness from the ordinary surface reconstruction. -/
theorem covered_checked {q : SurfaceQuery .blowupTwo} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ v, CheckedDescendant 0 q v := by
  change q ∈ BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups ∪ Finset.univ.image request at h
  rcases Finset.mem_union.mp h with h | h
  · exact BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups_checked h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(frame j).1, 0, accepted j⟩

set_option maxRecDepth 8192 in
-- The subset witness uses the same nested enumeration of previous requests.
/-- The two-point-blowup benchmark has 3,202 requests outside this verified union. -/
theorem card_remaining : (fewMarkingQueries .blowupTwo \ covered).card = 3202 := by
  have hs : covered ⊆ fewMarkingQueries .blowupTwo :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked (q := q) h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.2, card_covered]

end AxiomaticGW.GKM.BlowupHigherExceptionalDivisorBenchmark

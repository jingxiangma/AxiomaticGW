/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupRulingUnitPointBenchmark
public import AxiomaticGW.GKM.Fixtures.BlowupTwoSecondRulingPointPairReplay

/-! # Ordered point pairs in all three positive-plane classes of energy two

The second ruling uses the full shifted H calculation. Its point pair has
the same ordinary value as on the first ruling but a different full class.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupRulingPointBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants BlowupTwoPositivePlaneEnergyTwoPairs

set_option maxRecDepth 16384
attribute [local irreducible] BlowupShiftedPointBenchmark.withRows
  BlowupPositivePlaneEnergyTwoBenchmark.pairs fewMarkingQueries

/-- The original twelve pairs with the two orders of the second ruling's point pair. -/
def newRows := BlowupRulingUnitPointBenchmark.newRows ∪ secondRulingPointPoints

theorem fresh : Disjoint BlowupRulingUnitPointBenchmark.newRows secondRulingPointPoints := by
  decide +kernel

theorem pair_counts : newRows.card = 14 ∧
    ∀ c : Fin 3, ((BlowupPositivePlaneEnergyTwoBenchmark.pairs ∪ newRows).filter
      (fun j ↦ (requests j).beta = BlowupTwoPositivePlaneEnergyTwoSingletons.curves c)).card =
      ![100, 68, 68] c := by decide +kernel

theorem accepted {j : Fin 300} (h : j ∈ newRows) : CheckedDescendant 0 (requests j) (values j) :=
  (Finset.mem_union.mp h).elim BlowupRulingUnitPointBenchmark.accepted
    second_ruling_point_point_accepted

/-- Checked few-marking requests, retaining all higher exceptional classes. -/
def covered := BlowupShiftedPointBenchmark.withRows newRows

theorem card_covered : covered.card = 1307 := by
  rw [covered, BlowupShiftedPointBenchmark.card_withRows (s := newRows) (by decide +kernel),
    pair_counts.1]

theorem covered_checked {q : SurfaceQuery .blowupTwo} (hq : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ a, CheckedDescendant 0 q a :=
  BlowupShiftedPointBenchmark.withRows_checked (fun _ ↦ accepted) hq

theorem card_remaining : (fewMarkingQueries .blowupTwo \ covered).card = 3188 := by
  have hs : covered ⊆ fewMarkingQueries .blowupTwo :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.2, card_covered]

end AxiomaticGW.GKM.BlowupRulingPointBenchmark

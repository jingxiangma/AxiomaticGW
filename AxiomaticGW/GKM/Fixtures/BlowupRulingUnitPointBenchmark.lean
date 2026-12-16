/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupShiftedPointBenchmark
public import AxiomaticGW.GKM.Fixtures.BlowupTwoRulingUnitPointReplay

/-! # Ordered point–point and unit–point rows at energy two in the two-blowup benchmark -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupRulingUnitPointBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants BlowupTwoPositivePlaneEnergyTwoPairs

set_option maxRecDepth 16384
attribute [local irreducible] BlowupShiftedPointBenchmark.withRows
  BlowupPositivePlaneEnergyTwoBenchmark.pairs fewMarkingQueries

/-- The four shifted point–point queries together with eight unit–point ruling queries. -/
def newRows := shiftedPointPoints ∪ rulingUnitPoints

/-- The 300-row pair frame retains 100, 66 and 68 verified cases on 2L, E₂+L and E₁+L. -/
theorem pair_counts : newRows.card = 12 ∧
    ∀ c : Fin 3, ((BlowupPositivePlaneEnergyTwoBenchmark.pairs ∪ newRows).filter
      (fun j ↦ (requests j).beta = BlowupTwoPositivePlaneEnergyTwoSingletons.curves c)).card =
      ![100, 66, 68] c := by decide +kernel

/-- Checked mixed descendants bound to all twelve native pair rows. -/
theorem accepted {j : Fin 300} (h : j ∈ newRows) : CheckedDescendant 0 (requests j) (values j) :=
  (Finset.mem_union.mp h).elim shifted_point_point_accepted ruling_unit_point_accepted

/-- Full few-marking union after the two ruling unit–point profiles and both shifted point pairs. -/
def covered := BlowupShiftedPointBenchmark.withRows newRows

/-- The twelve rows are disjoint from the preceding 1,293 checked queries. -/
theorem card_covered : covered.card = 1305 := by
  rw [covered, BlowupShiftedPointBenchmark.card_withRows (s := newRows) (by decide +kernel),
    pair_counts.1]

/-- Every counted ordered request has a checked ordinary value at that query. -/
theorem covered_checked {q : SurfaceQuery .blowupTwo} (hq : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ a, CheckedDescendant 0 q a :=
  BlowupShiftedPointBenchmark.withRows_checked (fun _ ↦ accepted) hq

/-- Number of held two-blowup requests outside this union. -/
theorem card_remaining : (fewMarkingQueries .blowupTwo \ covered).card = 3190 := by
  have hs : covered ⊆ fewMarkingQueries .blowupTwo :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.2, card_covered]

end AxiomaticGW.GKM.BlowupRulingUnitPointBenchmark

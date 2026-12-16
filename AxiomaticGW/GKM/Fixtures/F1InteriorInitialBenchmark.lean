/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs
public import AxiomaticGW.Surfaces.Fixtures.F1LinePointProduct

/-! # The point product on H and the ordered hyperplane pairs on 3E and 4E -/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior.InitialBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)

/-- Use the indices of the original complement even after some rows are certified. -/
def rows : Finset (Fin 239) := insert 110 (Finset.univ.image HyperplanePairs.row)

theorem accepted {i : Fin 239} (hi : i ∈ rows) :
    CheckedDescendant 0 (requests i) (if i = 110 then 1 / 144 else 0) := by
  rcases Finset.mem_insert.mp hi with rfl | h
  · rw [if_pos rfl, show requests 110 = F1LinePointProduct.request by decide +kernel]
    exact F1LinePointProduct.accepted
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
  have hn : ∀ k, HyperplanePairs.row k ≠ 110 := by decide +kernel
  rw [if_neg (hn j)]
  exact HyperplanePairs.accepted j

def covered := F1EnergyFourMarkedBenchmark.covered ∪ rows.image requests

theorem card_covered : covered.card = 425 := by
  have hd : Disjoint F1EnergyFourMarkedBenchmark.covered (rows.image requests) := by
    apply Finset.disjoint_left.mpr
    intro q h hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact outside i h
  rw [covered, Finset.card_union_of_disjoint hd, F1EnergyFourMarkedBenchmark.card_covered,
    Finset.card_image_of_injective _ injective]
  decide +kernel

theorem covered_checked {q : SurfaceQuery X} (hq : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z := by
  rcases Finset.mem_union.mp hq with h | h
  · exact F1EnergyFourMarkedBenchmark.covered_checked h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  have hm : requests i ∈ Finset.univ.image requests := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [coverage] at hm
  exact ⟨(mem_fewMarkingQueries_iff _).mp (Finset.mem_sdiff.mp hm).1, _, accepted hi⟩

theorem card_remaining : (fewMarkingQueries X \ covered).card = 231 := by
  have hs : covered ⊆ fewMarkingQueries X :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1Interior.InitialBenchmark

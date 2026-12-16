/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupHigherExceptionalDivisorBenchmark
public import AxiomaticGW.GKM.Fixtures.BlowupTwoDoubleLineCompleteReplay

/-! # The two orders of a point and its first descendant on 2L and E₁+L -/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupShiftedPointBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open BlowupTwoPositivePlaneEnergyTwoPairs (requests values shiftedPointPoints)

set_option maxRecDepth 16384
attribute [local irreducible] BlowupHigherExceptionalDivisorBenchmark.covered
  BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups
  BlowupPositivePlaneEnergyTwoBenchmark.pairs fewMarkingQueries

/-- Extend the previous union by indexed pairs on the three energy-two positive-plane classes. -/
def withRows (s : Finset (Fin 300)) :=
  BlowupHigherExceptionalDivisorBenchmark.covered ∪ s.image requests

/-- The full native pair packet lies in the required few-marking domain. -/
theorem in_domain (j : Fin 300) : FewMarkingQuery (requests j) := by
  apply ((mem_fewMarkingsAtEnergy_iff _ 2).mp ?_).1
  rw [← BlowupTwoEnergyTwoNativeCoverage.complete]
  exact Finset.mem_image.mpr ⟨.inr (.inr (.inr j)), Finset.mem_univ _, rfl⟩

/-- Count new pairs after excluding the earlier cases and the higher exceptional face. -/
theorem card_withRows {s : Finset (Fin 300)}
    (fresh : ∀ j ∈ s,
      j ∉ BlowupPositivePlaneEnergyTwoBenchmark.pairs ∧ zeroDivisorPair? (requests j) ≠ some 0) :
    (withRows s).card = 1293 + s.card := by
  have hd : Disjoint BlowupHigherExceptionalDivisorBenchmark.covered (s.image requests) := by
    apply Finset.disjoint_left.mpr
    intro q hp hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    rw [BlowupHigherExceptionalDivisorBenchmark.covered, Finset.mem_union] at hp
    rcases hp with hold | he
    · exact (fresh j hj).1
        ((BlowupPositivePlaneEnergyTwoBenchmark.positive_pair_mem_iff j (fresh j hj).2).mp hold)
    · obtain ⟨k, _, eq⟩ := Finset.mem_image.mp he
      have hk : (BlowupTwoHigherExceptionalDivisorPairs.request k).beta 2 = 0 :=
        (by decide +kernel : ∀ k, (BlowupTwoHigherExceptionalDivisorPairs.request k).beta 2 = 0) k
      have hpos : 0 < (requests j).beta 2 :=
        (by decide +kernel : ∀ j, 0 < (requests j).beta 2) j
      rw [eq] at hk
      omega
  rw [withRows, Finset.card_union_of_disjoint hd,
    BlowupHigherExceptionalDivisorBenchmark.card_covered,
    Finset.card_image_of_injective _ BlowupPositivePlaneEnergyTwoBenchmark.pair_injective]

/-- Every newly counted query carries its ordinary proof at the full ordered packet input. -/
theorem withRows_checked {s : Finset (Fin 300)}
    (accepted : ∀ j ∈ s, CheckedDescendant 0 (requests j) (values j))
    {q : SurfaceQuery .blowupTwo} (h : q ∈ withRows s) :
    FewMarkingQuery q ∧ ∃ a, CheckedDescendant 0 q a := by
  rw [withRows, Finset.mem_union] at h
  rcases h with hp | hs
  · exact BlowupHigherExceptionalDivisorBenchmark.covered_checked hp
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨in_domain j, values j, accepted j hj⟩

/-- Counts within the native 300-row pair packet, by full class in the order 2L, E₂+L, E₁+L. -/
theorem pair_counts : shiftedPointPoints.card = 4 ∧ ∀ c : Fin 3,
    ((BlowupPositivePlaneEnergyTwoBenchmark.pairs ∪ shiftedPointPoints).filter
      (fun j ↦ (requests j).beta = BlowupTwoPositivePlaneEnergyTwoSingletons.curves c)).card =
      ![100, 62, 64] c := by decide +kernel

/-- The four shifted point–point requests adjoined to the established two-blowup corpus. -/
def covered := withRows shiftedPointPoints

/-- All four rows are new ordered requests in the 4,495-query benchmark. -/
theorem card_covered : covered.card = 1297 := by
  rw [covered, card_withRows (s := shiftedPointPoints) (by decide +kernel), pair_counts.1]

/-- Ordinary surface reconstruction for every member of this union. -/
theorem covered_checked {q : SurfaceQuery .blowupTwo} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ a, CheckedDescendant 0 q a :=
  withRows_checked (fun _ h ↦
    BlowupTwoPositivePlaneEnergyTwoPairs.shifted_point_point_accepted h) h

end AxiomaticGW.GKM.BlowupShiftedPointBenchmark

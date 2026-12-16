/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupHigherExceptionalDivisorBenchmark
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoHigherMarked

/-! # Higher-energy marked reductions on the two-point blowup

The finite difference applies to any continuation of the native energy-two pair packet.
The counts describe ordered requests with scalar formulas. Instantiating the existing
energy-one table supplies every higher-energy singleton expression. A numerical extension
still requires evaluating those expressions and checking the chosen energy-two rows.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoHigherMarkedBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open SurfaceTarget (blowupTwo)
open SurfaceGenusTwo.SingletonTransfer
open BlowupTwoPositivePlaneEnergyTwoPairs (requests values)
open BlowupHigherExceptionalDivisorBenchmark (covered)

attribute [local irreducible] BlowupHigherExceptionalDivisorBenchmark.covered
  BlowupPositivePlaneEnergyTwoBenchmark.twoBlowups additional fewMarkingQueries

private theorem pair_mem (j : Fin 300) : requests j ∈ fewMarkingsAtEnergy blowupTwo 2 := by
  rw [← BlowupTwoEnergyTwoNativeCoverage.complete]
  exact Finset.mem_image.mpr ⟨.inr (.inr (.inr j)), Finset.mem_univ _, rfl⟩

/-- Disjointness persists as further rows in the 300-query native packet are checked. -/
theorem disjoint (s : Finset (Fin 300)) :
    Disjoint (covered ∪ s.image requests) (additional blowupTwo) := by
  apply Finset.disjoint_left.mpr
  intro q hp ha
  obtain ⟨_, he, hf⟩ := (mem_additional q).mp ha
  obtain ⟨_, hpt, hz, hd⟩ := (fresh_iff q).mp hf
  rw [Finset.mem_union, covered, Finset.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · have hc : q.beta ≠ ![1, 1, 0] := by
      intro h
      apply he.ne'
      rw [h]
      decide +kernel
    exact BlowupDoubleExceptionalBenchmark.not_mem_previous
      ⟨by omega, by rw [hpt]; exact nofun, hc, by rw [hz]; exact nofun⟩
      (BlowupPositivePlaneEnergyTwoBenchmark.mem_base_of_energy_gt_two he hp)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    rw [(BlowupTwoHigherExceptionalDivisorPairs.frame j).2] at hd
    contradiction
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact he.ne' ((mem_fewMarkingsAtEnergy_iff _ _).mp (pair_mem j)).2

/-- The additional set always contributes exactly 1,162 distinct ordered requests. -/
theorem card_union (s : Finset (Fin 300)) :
    (covered ∪ s.image requests ∪ additional blowupTwo).card =
      (covered ∪ s.image requests).card + 1162 := by
  rw [Finset.card_union_of_disjoint (disjoint s), BlowupTwoHigherMarked.card_additional]

/-- The existing twenty-state table at zero, E₁, E₂ and the strict line suffices for
the 125 higher-energy singleton expressions. These expressions still contain lower-genus
contractions at the original curves. -/
theorem singleton_accepted :
    Accepted 0 (SingletonTransfer.singleton (BlowupTwoLineTable.candidate 0)) :=
  SingletonTransfer.accepted_of_table BlowupTwoLineTable.accepted

/-- Each of the 1,162 new labelled requests has a scalar reduction with the existing
checked table. This proves a formula and does not tabulate its numerical outputs. -/
theorem reduced {q : SurfaceQuery blowupTwo} (hq : q ∈ additional blowupTwo) :
    FewMarkingQuery q ∧ ∃ z,
      SingletonTransfer.evaluate?
        (SingletonTransfer.singleton (BlowupTwoLineTable.candidate 0) q.beta) q = some z ∧
      CheckedDescendant 0 q z :=
  SingletonTransfer.additional_checked singleton_accepted hq

/-- All original 1,293 witnesses, any checked continuation of the positive-plane pair
packet, and the higher-energy expressions at the certified twenty-state table. -/
theorem union_checked {s : Finset (Fin 300)}
    (old : ∀ j ∈ s, CheckedDescendant 0 (requests j) (values j))
    {q : SurfaceQuery blowupTwo}
    (hq : q ∈ covered ∪ s.image requests ∪ additional blowupTwo) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z := by
  rw [Finset.mem_union, Finset.mem_union] at hq
  rcases hq with (hp | hs) | ha
  · exact BlowupHigherExceptionalDivisorBenchmark.covered_checked hp
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨((mem_fewMarkingsAtEnergy_iff _ _).mp (pair_mem j)).1, values j, old j hj⟩
  · obtain ⟨hd, z, _, hz⟩ := reduced ha
    exact ⟨hd, z, hz⟩

end AxiomaticGW.GKM.BlowupTwoHigherMarkedBenchmark

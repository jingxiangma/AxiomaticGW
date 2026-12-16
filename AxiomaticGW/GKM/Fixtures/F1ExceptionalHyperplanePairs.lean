/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupDivisorBenchmarkCoverage
public import AxiomaticGW.GKM.Fixtures.F1ExceptionalHyperplaneReplay
public import AxiomaticGW.Surfaces.GenusTwoFewMarkingCounts

/-! # Hyperplane divisor pairs on the higher exceptional multiples of F₁

In classes 3E and 4E, the divisor equation replaces a primary H and a positive power
of H by the lowered point singleton: H has zero curve intersection and H² is the point.
Exceptional support kills that singleton. Both orders occur in the fixed benchmark.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1ExceptionalHyperplanePairs
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants

/-- The first index selects 3E or 4E. The second places the primary H first or last. -/
def request (j : Bool × Bool) : SurfaceQuery .hirzebruchOne :=
  let e := if j.1 then 4 else 3
  ⟨2, ![e, 0], if j.2 then [⟨.hyperplane, e + 1⟩, ⟨.hyperplane, 0⟩] else
    [⟨.hyperplane, 0⟩, ⟨.hyperplane, e + 1⟩]⟩

/-- Both marking orders in both classes satisfy the dimension constraint and the original
divisor equation with the supported point singleton. -/
theorem frame (j : Bool × Bool) :
    FewMarkingQuery (request j) ∧ exceptionalDivisorPair? (request j) = some 0 := by
  obtain ⟨h, l⟩ := j
  cases h <;> cases l <;> unfold FewMarkingQuery <;> decide +kernel

/-- Each of the four additional ordinary descendants vanishes. -/
theorem accepted (j : Bool × Bool) : CheckedDescendant 0 (request j) 0 :=
  .exceptionalDivisor (frame j).2

private theorem outside (h l : Bool) :
    request (h, l) ∉ BlowupDivisorBenchmarkCoverage.oneBlowup := by
  let q := request (h, l)
  have he : 2 < SurfaceTarget.hirzebruchOne.effective.energy q.beta := by
    cases h <;> cases l <;> decide +kernel
  have hp : exceptionalPointQueryValue? q = none := by cases h <;> cases l <;> decide +kernel
  have hz : zeroDivisorPair? q = none := by cases h <;> cases l <;> decide +kernel
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_union.mp hm with hm | hm
    · rcases Finset.mem_union.mp hm with hm | hm
      · rw [GenusTwoEnergyOne.OneBlowup.coverage, mem_fewMarkingsAtEnergy_iff] at hm
        exact he.not_ge (hm.2.le.trans (by decide : 1 ≤ 2))
      · rw [F1EnergyTwo.coverage, mem_fewMarkingsAtEnergy_iff] at hm
        exact he.not_ge hm.2.le
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hs := (GenusTwoExceptionalFewMarkings.OneBlowup.accepted i).2
      rw [hi] at hs
      cases hp.symm.trans hs
  · cases hz.symm.trans ((ZeroDivisorBenchmark.mem_additionalSuite _).mp hm).2.2

/-- The four new ordered requests together with the previous 263-row F₁ frame. -/
def covered : Finset (SurfaceQuery .hirzebruchOne) :=
  BlowupDivisorBenchmarkCoverage.oneBlowup ∪ Finset.univ.image request

/-- The four additional benchmark queries are exactly the native archive's full ordered requests. -/
theorem native_frame :
    Finset.univ.image request = Finset.univ.image F1ExceptionalHyperplaneReplay.requests := by
  decide +kernel

/-- Each native row belongs to the enlarged benchmark with its independently reconstructed value. -/
theorem native_checked (i : Fin 4) :
    F1ExceptionalHyperplaneReplay.requests i ∈ covered ∧
      CheckedDescendant 0 (F1ExceptionalHyperplaneReplay.requests i)
        (F1ExceptionalHyperplaneReplay.values i) := by
  refine ⟨Finset.mem_union_right _ ?_,
    .exceptionalDivisor (F1ExceptionalHyperplaneReplay.ordinary_replay i)⟩
  rw [native_frame]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The higher exceptional divisor requests are disjoint from all previous F₁ slices. -/
theorem disjoint :
    Disjoint BlowupDivisorBenchmarkCoverage.oneBlowup (Finset.univ.image request) := by
  apply Finset.disjoint_left.mpr
  intro q hq hm
  obtain ⟨⟨h, l⟩, _, rfl⟩ := Finset.mem_image.mp hm
  exact outside h l hq

/-- Exactly 267 distinct ordered requests in the fixed F₁ benchmark have these certificates. -/
theorem card_covered : covered.card = 267 := by
  rw [covered, Finset.card_union_of_disjoint disjoint,
    BlowupDivisorBenchmarkCoverage.benchmark_sizes.1]
  decide +kernel

/-- Every counted request remains bound to its original full class, marking order and value. -/
theorem covered_checked {q : SurfaceQuery .hirzebruchOne} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ v, CheckedDescendant 0 q v := by
  rcases Finset.mem_union.mp h with h | h
  · exact BlowupDivisorBenchmarkCoverage.oneBlowup_checked h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(frame j).1, 0, accepted j⟩

/-- The complementary F₁ benchmark has 389 ordered requests. -/
theorem card_remaining : (fewMarkingQueries .hirzebruchOne \ covered).card = 389 := by
  have hs : covered ⊆ fewMarkingQueries .hirzebruchOne :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1ExceptionalHyperplanePairs

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1HigherExceptionalHyperplaneBenchmark
public import AxiomaticGW.GKM.Fixtures.F1HigherMarkedBenchmark

/-! # Ordered unit and exceptional reductions on 3E and 4E of F₁

Each block starts with the unit and exceptional singletons. Then come string,
dilaton and primary E applied to each singleton, followed by the six reversed
pairs. The divisor rule retains both the curve term and the lowered cup term.
In particular the primary E against E needs the signed point correction.

These are 28 of the existing 132 symbolic requests. The union count records
the size of a request set. Numerical coverage additionally requires the
singleton values and their marked evaluations.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1HigherExceptionalFrame
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1HigherExceptionalHyperplane (X beta degree)

/-- The first fourteen rows concern 3E and the second fourteen concern 4E. -/
def block (i : Fin 28) : Bool := decide (14 ≤ i.val)

/-- Singleton and ordered string, dilaton and divisor requests at the prescribed powers. -/
def request (i : Fin 28) : SurfaceQuery .hirzebruchOne :=
  let j := i.val % 14
  let a : SurfaceBasisLabel X := if j % 2 = 0 then .unit else .exceptional 0
  let s : SurfaceInsertion X := ⟨a, degree (block i) + 2 - a.codimension⟩
  let c := beta (block i)
  let rev := decide (8 ≤ j)
  if j < 2 then ⟨2, c, [s]⟩ else
    match (j - 2) % 6 / 2 with
    | 0 => UnitEquation.string.pair rev c s
    | 1 => UnitEquation.dilaton.pair rev c s
    | _ => divisorPair rev c (.exceptional 0) s

/-- Marked reductions preserve every effective coordinate. -/
theorem beta_eq (i : Fin 28) : (request i).beta = beta (block i) := by
  revert i
  decide +kernel

/-- Each proposed value follows from the checked singleton table at the very same class. -/
theorem accepted (i : Fin 28) {v : SurfaceBasisLabel X → ℚ} {z : ℚ}
    (hv : ∀ a, queryValue? 0 (SingletonTransfer.request (beta (block i)) a) = some (v a))
    (hz : SingletonTransfer.evaluate? v (request i) = some z) :
    CheckedDescendant 0 (request i) z := by
  refine SingletonTransfer.evaluate_checked ?_ hz
  rw [beta_eq]
  exact hv

private theorem frame (i : Fin 28) :
    request i ∈ SingletonTransfer.additional .hirzebruchOne ∧
      request i ∉ Finset.univ.image F1HigherExceptionalHyperplaneBenchmark.request := by
  rw [SingletonTransfer.mem_additional]
  revert i
  unfold FewMarkingQuery
  decide +kernel

/-- Membership uses the original virtual dimension and energy constraints. -/
theorem member (i : Fin 28) : FewMarkingQuery (request i) :=
  ((SingletonTransfer.mem_additional _).mp (frame i).1).1

/-- Earlier certificates on F₁ cover none of the requests in these two blocks. -/
theorem disjoint :
    Disjoint F1HigherExceptionalHyperplaneBenchmark.covered (Finset.univ.image request) := by
  apply Finset.disjoint_left.mpr
  intro q hm hi
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ha, hh⟩ := frame i
  obtain ⟨_, he, hf⟩ := (SingletonTransfer.mem_additional _).mp ha
  obtain ⟨_, hp, hz, hd⟩ := (SingletonTransfer.fresh_iff _).mp hf
  rcases Finset.mem_union.mp hm with hm | hm
  · refine F1HigherExceptionalHyperplaneBenchmark.not_mem_previous he hp hz ?_ hm
    rintro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    rw [← hj] at hd
    cases hd.symm.trans (F1ExceptionalHyperplanePairs.frame j).2
  · exact hh hm

/-- All full queries are distinct, including both marking orders. -/
theorem card_added : (Finset.univ.image request).card = 28 := by decide +kernel

/-- The two blocks already belong to the higher-energy formula suite. -/
theorem subset_further : Finset.univ.image request ⊆ F1HigherMarkedBenchmark.further := by
  intro q h
  have hn := fun hm ↦ Finset.disjoint_left.mp disjoint hm h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_sdiff.mpr ⟨(frame i).1, hn⟩

/-- Exactly 104 of the 132 symbolic requests lie outside these two blocks. -/
theorem card_further_remaining :
    (F1HigherMarkedBenchmark.further \ Finset.univ.image request).card = 104 := by
  rw [Finset.card_sdiff_of_subset subset_further, F1HigherMarkedBenchmark.card_further, card_added]

/-- The union of the previous numerical frame with the new requests. -/
def covered : Finset (SurfaceQuery .hirzebruchOne) :=
  F1HigherExceptionalHyperplaneBenchmark.covered ∪ Finset.univ.image request

/-- Size of the enlarged request frame, independently of any proposed answers. -/
theorem card_covered : covered.card = 313 := by
  rw [covered, Finset.card_union_of_disjoint disjoint,
    F1HigherExceptionalHyperplaneBenchmark.card_covered, card_added]

/-- Each counted query has an ordinary certificate once the 28 values have been checked. -/
theorem covered_checked {values : Fin 28 → ℚ}
    (checked : ∀ i, CheckedDescendant 0 (request i) (values i))
    {q : SurfaceQuery .hirzebruchOne} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z := by
  rcases Finset.mem_union.mp h with h | h
  · exact F1HigherExceptionalHyperplaneBenchmark.covered_checked h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨member i, values i, checked i⟩

/-- Number of ordered queries outside the enlarged frame. -/
theorem card_remaining : (fewMarkingQueries .hirzebruchOne \ covered).card = 343 := by
  have hs : covered ⊆ fewMarkingQueries .hirzebruchOne := by
    intro q h
    apply (mem_fewMarkingQueries_iff q).mpr
    rcases Finset.mem_union.mp h with h | h
    · exact (F1HigherExceptionalHyperplaneBenchmark.covered_checked h).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact member i
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1HigherExceptionalFrame

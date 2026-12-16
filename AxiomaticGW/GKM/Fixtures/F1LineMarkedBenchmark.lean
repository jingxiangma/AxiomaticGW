/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1HigherExceptionalBenchmark
public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletons

/-! # Singletons and ordered marked equations at E + F on the first blowup

The four singletons give fourteen marked equations and their reversals.
The two primary E equations with surviving H or point have already been
counted by the zero-divisor test. The other two use the cup term alone.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1LineMarkedBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X line)
open BlowupF1FiberOneMarking (labels)

/-- The four singletons followed by fourteen pairs in each marking order.
Each full block tests string, dilaton, H, then E with a surviving unit or E. -/
def requests (i : Fin 32) : SurfaceQuery X :=
  let j := (i.val - 4) % 14
  let a := labels ⟨if j = 13 then 2 else j % 4, by split <;> omega⟩
  let s : SurfaceInsertion X := ⟨a, 5 - a.codimension⟩
  let rev := decide (18 ≤ i.val)
  if h : i.val < 4 then F1LineSingleton.requests ⟨i.val, h⟩ else
    match j / 4 with
    | 0 => UnitEquation.string.pair rev line s
    | 1 => UnitEquation.dilaton.pair rev line s
    | 2 => divisorPair rev line .hyperplane s
    | _ => divisorPair rev line (.exceptional 0) s

/-- In the divisor blocks H intersects the curve once and E has intersection zero.
The extra terms come from H·1 = H, H² = pt, E·1 = E and E² = −pt. -/
def values (i : Fin 32) : ℚ :=
  let j := (i.val - 4) % 14
  let v := F1LineSingleton.values
  let z := v ⟨j % 4, by omega⟩
  if h : i.val < 4 then v ⟨i.val, h⟩ else
    match j / 4 with
    | 0 => z
    | 1 => 3 * z
    | 2 => z + (if j = 8 then v 1 else if j = 9 then v 3 else 0)
    | _ => if j = 12 then v 2 else -v 3

private def vector : SurfaceBasisLabel X → ℚ
  | .unit => F1LineSingleton.values 0
  | .hyperplane => F1LineSingleton.values 1
  | .exceptional _ => F1LineSingleton.values 2
  | .point => F1LineSingleton.values 3

private theorem singletons (a : SurfaceBasisLabel X) :
    queryValue? 0 (SingletonTransfer.request line a) = some (vector a) := by
  cases a with
  | unit => exact F1LineSingleton.accepted 0
  | hyperplane => exact F1LineSingleton.accepted 1
  | exceptional i =>
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    exact F1LineSingleton.accepted 2
  | point => exact F1LineSingleton.accepted 3

/-- Each number is checked by the original evaluator or its signed marked law. -/
theorem accepted (i : Fin 32) : CheckedDescendant 0 (requests i) (values i) := by
  have hz : SingletonTransfer.evaluate? vector (requests i) = some (values i) := by
    fin_cases i <;> decide +kernel
  refine SingletonTransfer.evaluate_checked ?_ hz
  have hb : ∀ j, (requests j).beta = line := by decide +kernel
  rw [hb]
  exact singletons

/-- A fresh transfer at positive plane degree lies outside all numerical rows
through the higher exceptional checkpoint. -/
theorem outside_exceptional {q : SurfaceQuery X} (ha : q ∈ SingletonTransfer.additional X)
    (hpos : q.beta 1 ≠ 0) : q ∉ F1HigherExceptionalFrame.covered := by
  intro hm
  obtain ⟨_, he, hs⟩ := (SingletonTransfer.mem_additional _).mp ha
  obtain ⟨_, hp, hz, hd⟩ := (SingletonTransfer.fresh_iff _).mp hs
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_union.mp hm with hm | hm
    · refine F1HigherExceptionalHyperplaneBenchmark.not_mem_previous he hp hz ?_ hm
      rintro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      rw [← hj] at hd
      cases hd.symm.trans (F1ExceptionalHyperplanePairs.frame j).2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact hpos ((by decide +kernel :
        ∀ k, (F1HigherExceptionalHyperplaneBenchmark.request k).beta 1 = 0) j)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    exact hpos ((by decide +kernel : ∀ k, (F1HigherExceptionalFrame.request k).beta 1 = 0) j)

theorem frame (i : Fin 32) :
    requests i ∈ SingletonTransfer.additional X ∧ (requests i).beta = line := by
  rw [SingletonTransfer.mem_additional]
  revert i
  unfold FewMarkingQuery
  decide +kernel

/-- The previous 313 numerical certificates are disjoint from these ordered queries. -/
theorem disjoint :
    Disjoint F1HigherExceptionalFrame.covered (Finset.univ.image requests) := by
  apply Finset.disjoint_left.mpr
  intro q hm hi
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
  exact outside_exceptional (frame i).1 (by rw [(frame i).2]; decide +kernel) hm

/-- Numerical coverage with the new 32 queries. -/
def covered := F1HigherExceptionalFrame.covered ∪ Finset.univ.image requests

theorem card_covered : covered.card = 345 := by
  rw [covered, Finset.card_union_of_disjoint disjoint, F1HigherExceptionalFrame.card_covered]
  decide +kernel

/-- Every member has an ordinary certificate for exactly that ordered query. -/
theorem covered_checked {q : SurfaceQuery X} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z := by
  rcases Finset.mem_union.mp h with h | h
  · exact F1HigherExceptionalBenchmark.covered_checked h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨((SingletonTransfer.mem_additional _).mp (frame i).1).1, values i, accepted i⟩

theorem card_remaining : (fewMarkingQueries X \ covered).card = 311 := by
  have hs : covered ⊆ fewMarkingQueries X :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1LineMarkedBenchmark

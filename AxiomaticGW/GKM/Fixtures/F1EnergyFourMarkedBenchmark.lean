/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1LineMarkedBenchmark
public import AxiomaticGW.Surfaces.Fixtures.F1EnergyFourSingletons

/-! # The remaining ordered singleton reductions on the first blowup

At 2F and H + E, each four-entry table contributes eight string, eight
dilaton and sixteen divisor equations. The intersection numbers differ
at the two curves. The cup correction uses the original ordered input.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1EnergyFourMarkedBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X line)
open F1EnergyFourSingleton (beta)
open BlowupF1FiberOneMarking (labels)

/-- Each block begins with four singleton keys in the original basis order. -/
def block (i : Fin 72) : Bool := decide (36 ≤ i.val)

/-- After the singletons, the marked rows have the extra mark first, then last. -/
def requests (i : Fin 72) : SurfaceQuery X :=
  let b := block i
  let n := i.val % 36
  let j := (n - 4) % 16
  let a := labels ⟨j % 4, by omega⟩
  let s : SurfaceInsertion X := ⟨a, 6 - a.codimension⟩
  let rev := decide (20 ≤ n)
  if h : n < 4 then F1EnergyFourSingleton.requests b ⟨n, h⟩ else
    match j / 4 with
    | 0 => UnitEquation.string.pair rev (beta b) s
    | 1 => UnitEquation.dilaton.pair rev (beta b) s
    | 2 => divisorPair rev (beta b) .hyperplane s
    | _ => divisorPair rev (beta b) (.exceptional 0) s

/-- H and E pair with 2F as (2,2) and with H+E as (1,−1). -/
def values (i : Fin 72) : ℚ :=
  let b := block i
  let n := i.val % 36
  let j := (n - 4) % 16
  let v := F1EnergyFourSingleton.values b
  let z := v ⟨j % 4, by omega⟩
  if h : n < 4 then v ⟨n, h⟩ else
    match j / 4 with
    | 0 => z
    | 1 => 3 * z
    | 2 => (if b then 1 else 2) * z + (if j = 8 then v 1 else if j = 9 then v 3 else 0)
    | _ => (if b then -1 else 2) * z + (if j = 12 then v 2 else if j = 14 then -v 3 else 0)

private def vector (b : Bool) : SurfaceBasisLabel X → ℚ
  | .unit => F1EnergyFourSingleton.values b 0
  | .hyperplane => F1EnergyFourSingleton.values b 1
  | .exceptional _ => F1EnergyFourSingleton.values b 2
  | .point => F1EnergyFourSingleton.values b 3

private theorem singletons (b : Bool) (a : SurfaceBasisLabel X) :
    queryValue? 0 (SingletonTransfer.request (beta b) a) = some (vector b a) := by
  cases a with
  | unit => cases b <;> exact F1EnergyFourSingleton.accepted _ 0
  | hyperplane => cases b <;> exact F1EnergyFourSingleton.accepted _ 1
  | exceptional i =>
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    cases b <;> exact F1EnergyFourSingleton.accepted _ 2
  | point => cases b <;> exact F1EnergyFourSingleton.accepted _ 3

theorem frame (i : Fin 72) :
    requests i ∈ SingletonTransfer.additional X ∧ (requests i).beta = beta (block i) := by
  rw [SingletonTransfer.mem_additional]
  revert i
  unfold FewMarkingQuery
  decide +kernel

/-- Verify every marked contribution against the checked four-entry table at that curve. -/
theorem accepted (i : Fin 72) : CheckedDescendant 0 (requests i) (values i) := by
  have hz : SingletonTransfer.evaluate? (vector (block i)) (requests i) = some (values i) := by
    fin_cases i <;> decide +kernel
  refine SingletonTransfer.evaluate_checked ?_ hz
  rw [(frame i).2]
  exact singletons _

/-- Both blocks are disjoint from all previous numerical certificates. -/
theorem disjoint :
    Disjoint F1LineMarkedBenchmark.covered (Finset.univ.image requests) := by
  apply Finset.disjoint_left.mpr
  intro q hm hi
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_union.mp hm with hm | hm
  · exact F1LineMarkedBenchmark.outside_exceptional (frame i).1
      (by rw [(frame i).2]; cases block i <;> decide +kernel) hm
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have h := congrArg SurfaceQuery.beta hj
    rw [(F1LineMarkedBenchmark.frame j).2, (frame i).2] at h
    exact (by decide +kernel : ∀ b, line ≠ beta b) (block i) h

/-- Numerical union of all the verified singletons and earlier ordered rows. -/
def covered := F1LineMarkedBenchmark.covered ∪ Finset.univ.image requests

theorem card_covered : covered.card = 417 := by
  rw [covered, Finset.card_union_of_disjoint disjoint, F1LineMarkedBenchmark.card_covered]
  decide +kernel

theorem covered_checked {q : SurfaceQuery X} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z := by
  rcases Finset.mem_union.mp h with h | h
  · exact F1LineMarkedBenchmark.covered_checked h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨((SingletonTransfer.mem_additional _).mp (frame i).1).1, values i, accepted i⟩

theorem card_remaining : (fewMarkingQueries X \ covered).card = 239 := by
  have hs : covered ⊆ fewMarkingQueries X :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1EnergyFourMarkedBenchmark

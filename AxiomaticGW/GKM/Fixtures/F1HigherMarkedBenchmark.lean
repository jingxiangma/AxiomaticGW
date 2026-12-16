/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1HigherExceptionalHyperplaneBenchmark
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1FiberHReduction
public import AxiomaticGW.Surfaces.GenusTwoSingletonTransferBound

/-! # Higher-energy singleton and marked reductions on the first blowup

Only canonical entries at zero and E are needed for the low-power ends of these
transfers. The signed square terms still use the original full curve classes.
These formulas include the eighteen numerically checked exceptional hyperplane
requests. A formula here does not assert agreement with a localization archive.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1HigherMarkedBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open BlowupF1FiberHReduction (boundary)
open SurfaceGenusTwoBlowupBoundedCertificate (checkTable states)
open SurfaceGenusTwo.SingletonTransfer (additional rows singleton evaluate?)

/-- There are eight canonical keys through energy one, all on the exceptional face. -/
theorem terminal_check : (states .hirzebruchOne 1).length = 8 ∧
    checkTable 0 1 boundary = true := by decide +kernel

/-- These two layers require exactly twenty singleton keys. -/
theorem card_inputs :
    ((SingletonTransfer.inputKeys .hirzebruchOne).image
      (fun p ↦ SingletonTransfer.request p.1 p.2)).card = 20 := by
  rw [Finset.card_image_of_injective _ SingletonTransfer.request_injective]
  decide +kernel

/-- Formula counts relative to the 267-row frame, before removing the eighteen
higher exceptional hyperplane queries. -/
theorem card_rows : (rows .hirzebruchOne 3).card = 55 ∧ (rows .hirzebruchOne 4).card = 95 := by
  constructor <;> rw [SingletonTransfer.card_eq _ _ (by decide) (by decide)] <;> decide +kernel

/-- The full signed transfer at the original curve determines each ordered answer. -/
theorem computed {q : SurfaceQuery .hirzebruchOne} (h : q ∈ additional .hirzebruchOne) :
    FewMarkingQuery q ∧ ∃ z, evaluate? (singleton boundary q.beta) q = some z ∧
      CheckedDescendant 0 q z :=
  SingletonTransfer.additional_checked (SingletonTransfer.accepted_of_table terminal_check.2) h

private theorem disjoint :
    Disjoint F1ExceptionalHyperplanePairs.covered (additional .hirzebruchOne) := by
  apply Finset.disjoint_left.mpr
  intro q hm ht
  obtain ⟨_, he, hf⟩ := (SingletonTransfer.mem_additional q).mp ht
  obtain ⟨_, hp, hz, hd⟩ := (SingletonTransfer.fresh_iff q).mp hf
  refine F1HigherExceptionalHyperplaneBenchmark.not_mem_previous he hp hz ?_ hm
  rintro h
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
  cases hd.symm.trans (F1ExceptionalHyperplanePairs.frame j).2

private theorem included :
    Finset.univ.image F1HigherExceptionalHyperplaneBenchmark.request ⊆
      additional .hirzebruchOne := by
  intro q h
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
  rw [SingletonTransfer.mem_additional]
  revert j
  unfold FewMarkingQuery
  decide +kernel

/-- Every further request with a checked formula, excluding all earlier numerical rows. -/
def further := additional .hirzebruchOne \ F1HigherExceptionalHyperplaneBenchmark.covered

/-- The 150 checked formulas add 132 requests to the 285 numerical rows. -/
theorem card_further : further.card = 132 := by
  have hr : further = additional .hirzebruchOne \
      Finset.univ.image F1HigherExceptionalHyperplaneBenchmark.request := by
    ext q
    simp only [further, F1HigherExceptionalHyperplaneBenchmark.covered,
      Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h ↦ ⟨h.1, fun hx ↦ h.2 (.inr hx)⟩, fun h ↦
      ⟨h.1, fun hx ↦ hx.elim (fun hp ↦ Finset.disjoint_left.mp disjoint hp h.1) h.2⟩⟩
  rw [hr, Finset.card_sdiff_of_subset included, SingletonTransfer.card_additional_eq,
    card_rows.1, card_rows.2, F1HigherExceptionalHyperplaneBenchmark.card_added]

open F1HigherExceptionalHyperplane (beta)

private theorem hyperplane_value (b : Bool) :
    SingletonTransfer.singleton boundary (beta b) .hyperplane = 0 := by
  have hq : SingletonTransfer.request (beta b) .hyperplane =
      F1HigherExceptionalHyperplane.request b := by cases b <;> decide +kernel
  have ht := SingletonTransfer.accepted terminal_check.2 (beta b) .hyperplane
  rw [hq, F1HigherExceptionalHyperplane.accepted] at ht
  exact (Option.some.inj ht).symm

private theorem hyperplane_only (b : Bool) (p : Option (Fin 4 × Bool))
    (v : SurfaceBasisLabel .hirzebruchOne → ℚ) (hv : v .hyperplane = 0) :
    evaluate? v (F1HigherExceptionalHyperplaneBenchmark.request (b, p)) = some 0 := by
  have he : v = (fun j ↦ if j = .hyperplane then 0 else v j) := by
    funext j
    split
    · subst j
      exact hv
    · rfl
  trans evaluate? 0 (F1HigherExceptionalHyperplaneBenchmark.request (b, p))
  · rw [he]
    rcases p with _ | ⟨j, rev⟩
    · cases b <;> rfl
    · cases b <;> fin_cases j <;> cases rev <;> rfl
  · revert b p
    decide +kernel

/-- The transfer specializes to the independently checked value on all eighteen overlaps. -/
theorem hyperplane_agreement (b : Bool) (p : Option (Fin 4 × Bool)) :
    evaluate? (SingletonTransfer.singleton boundary (beta b))
      (F1HigherExceptionalHyperplaneBenchmark.request (b, p)) = some 0 :=
  hyperplane_only b p _ (hyperplane_value b)

end AxiomaticGW.GKM.F1HigherMarkedBenchmark

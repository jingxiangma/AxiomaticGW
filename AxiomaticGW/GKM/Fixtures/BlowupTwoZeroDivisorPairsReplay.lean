/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoZeroDivisorPairs
public import AxiomaticGW.GKM.Fixtures.ZeroDivisorPairsReplay

/-! # The full two-point blowup comparison for the seed-free divisor equation

In each positive energy through four the native rows exhaust the independently defined
divisor benchmark. At either exceptional pivot the ordered marked divisor equation gives
the same zero as the full two-character function and its regular specialization.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoZeroDivisorPairs
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants ZeroDivisorBenchmark

/-- Each incoming key has the required dimension and both of its divisor terms vanish. -/
theorem frame (j : Fin 180) :
    FewMarkingQuery (requests j) ∧ zeroDivisorPair? (requests j) = some 0 :=
  (by unfold FewMarkingQuery; decide +kernel :
    ∀ i, FewMarkingQuery (requests i) ∧ zeroDivisorPair? (requests i) = some 0) j

theorem requests_injective : Function.Injective requests := by
  have mono : StrictMono (fun i ↦ ZeroDivisorPairsReplay.pairOrder (requests i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    decide +kernel
  exact fun _ _ h ↦ mono.injective (congrArg ZeroDivisorPairsReplay.pairOrder h)

/-- The four independent counts are 24, 42, 48 and 66. -/
theorem coverage : Finset.univ.image requests = ZeroDivisorPairsReplay.suite .blowupTwo := by
  apply ZeroDivisorPairsReplay.coverage_of_frame requests requests_injective frame
  simp only [card_rows.2, Fin.sum_univ_four]
  decide +kernel

theorem coverage_at (e : Fin 4) :
    (Finset.univ.image requests).filter
      (fun q ↦ SurfaceTarget.blowupTwo.effective.energy q.beta = e.val + 1) =
        rows .blowupTwo (e.val + 1) :=
  ZeroDivisorPairsReplay.coverage_at_of_suite _ coverage e

/-- The unique native row for an ordered benchmark input agrees with the original
arithmetic reconstruction at either pivot, both before and after specialization. -/
theorem unique_comparison {q : SurfaceQuery .blowupTwo} (hq : q ∈ ZeroDivisorPairsReplay.suite _)
    (pivot : Fin SurfaceTarget.blowupTwo.blowups) :
    ∃! i, requests i = q ∧ values i = 0 ∧ equivariant i = 0 ∧
      EquivariantCoefficients.Specializes (equivariant i) 0 ∧
      divisorPairValue? pivot q = some 0 ∧ CheckedDescendant pivot q 0 := by
  rw [← coverage] at hq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  have h := (frame i).2
  have hz : values i = 0 := (by decide +kernel : ∀ j, values j = 0) i
  refine ⟨i, ⟨rfl, hz, ?_, hz ▸ specializes i, zeroDivisorPair?_original pivot _ h,
    zeroDivisorPair?_checked pivot _ h⟩, fun j hj ↦ requests_injective hj.1⟩
  rw [equivariant_eq_ordinary, hz, Rat.cast_zero]

end AxiomaticGW.GKM.BlowupTwoZeroDivisorPairs

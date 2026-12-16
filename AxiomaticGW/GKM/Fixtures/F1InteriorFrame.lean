/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1EnergyFourMarkedBenchmark
public import AxiomaticGW.Surfaces.GenusTwoPairTerms

/-! # The remaining ordered two-marked requests on F₁

After the singleton reductions each marking has total codimension at least two.
On 3E and 4E the exceptional point support test has already covered every
point insertion. The original order is kept for descendants. Only the leading
ancestor keys are identified under interchange of the two occurrences.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)
open BlowupF1FiberOneMarking (labels)

set_option maxRecDepth 16384

/-- Curve blocks in the order 2F, H, H + E, 3E, 4E, in (E,F) coordinates. -/
def curve (i : Fin 239) : X.Curve :=
  if i.val < 64 then ![0, 2] else if i.val < 112 then ![1, 1] else
    if i.val < 176 then ![2, 1] else if i.val < 203 then ![3, 0] else ![4, 0]

def offset (c : X.Curve) : ℕ :=
  match c 0 with
  | 0 => 0
  | 1 => 64
  | 2 => 112
  | 3 => 176
  | _ => 203

def width (c : X.Curve) : ℕ := if c 1 = 0 then 3 else 4

def degree (c : X.Curve) : ℕ := c 0 + 2 * c 1

/-- Total codimension at the first marking increases from 2 to energy + 1. -/
def first (i : Fin 239) : SurfaceInsertion X :=
  let c := curve i
  let j := i.val - offset c
  let a := labels ⟨(j / degree c / width c) % 4, by omega⟩
  ⟨a, j % degree c + 2 - a.codimension⟩

/-- The second total codimension is fixed by the virtual dimension. -/
def second (i : Fin 239) : SurfaceInsertion X :=
  let c := curve i
  let j := i.val - offset c
  let b := labels ⟨(j / degree c % width c) % 4, by omega⟩
  ⟨b, degree c + 1 - j % degree c - b.codimension⟩

/-- The two labels vary lexicographically within each curve block. -/
def requests (i : Fin 239) : SurfaceQuery X := ⟨2, curve i, [first i, second i]⟩

def position : SurfaceBasisLabel X → ℕ
  | .unit => 0
  | .hyperplane => 1
  | .exceptional _ => 2
  | .point => 3

def indexOf (q : SurfaceQuery X) : ℕ :=
  match q.insertions with
  | [a, b] => offset q.beta + (position a.label * width q.beta + position b.label) *
      degree q.beta + (a.psi + a.label.codimension - 2)
  | _ => 0

theorem injective : Function.Injective requests := by
  have h : ∀ i, indexOf (requests i) = i.val := by decide +kernel
  intro i j hij
  exact Fin.ext ((h i).symm.trans ((congrArg indexOf hij).trans (h j)))

private def interior (q : SurfaceQuery X) : Bool :=
  match q.insertions with
  | [a, b] => decide (2 ≤ a.psi + a.label.codimension ∧ 2 ≤ b.psi + b.label.codimension)
  | _ => false

set_option maxHeartbeats 1600000 in
-- Check all 239 ordered requests against the support and reduction tests.
private theorem frame (i : Fin 239) :
    FewMarkingQuery (requests i) ∧ 2 < X.effective.energy (requests i).beta ∧
      exceptionalPointQueryValue? (requests i) = none ∧ zeroDivisorPair? (requests i) = none ∧
      interior (requests i) = true := by
  revert i
  unfold FewMarkingQuery
  decide +kernel

private theorem excludes {ι : Type} [Fintype ι] (f : ι → SurfaceQuery X)
    (hf : ∀ j, interior (f j) = false) (i : Fin 239) :
    requests i ∉ Finset.univ.image f := by
  intro hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have h := hf j
  rw [hj, (frame i).2.2.2.2] at h
  cases h

theorem outside (i : Fin 239) : requests i ∉ F1EnergyFourMarkedBenchmark.covered := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_union.mp hm with hm | hm
    · rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · obtain ⟨_, he, hp, hz, _⟩ := frame i
          exact F1HigherExceptionalHyperplaneBenchmark.not_mem_previous he hp hz
            (excludes F1ExceptionalHyperplanePairs.request (by decide +kernel) i) hm
        · exact excludes F1HigherExceptionalHyperplaneBenchmark.request (by decide +kernel) i hm
      · exact excludes F1HigherExceptionalFrame.request (by decide +kernel) i hm
    · exact excludes F1LineMarkedBenchmark.requests (by decide +kernel) i hm
  · exact excludes F1EnergyFourMarkedBenchmark.requests (by decide +kernel) i hm

/-- Exact complement of the 417 previously checked ordered queries. -/
theorem coverage : Finset.univ.image requests =
    fewMarkingQueries X \ F1EnergyFourMarkedBenchmark.covered := by
  apply Finset.eq_of_subset_of_card_le
  · intro q h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_sdiff.mpr ⟨(mem_fewMarkingQueries_iff _).mpr (frame i).1, outside i⟩
  · rw [F1EnergyFourMarkedBenchmark.card_remaining, Finset.card_image_of_injective _ injective,
      Finset.card_univ, Fintype.card_fin]

/-- Leading ancestor with both occurrences, including repeated insertions. -/
def leading (i : Fin 239) : SurfaceAncestorKey X := pairKey (curve i) (first i) (second i)

/-- Index of the reversed ordered request. -/
def swapIndex (i : Fin 239) : Fin 239 :=
  ⟨indexOf ⟨2, curve i, [second i, first i]⟩ % 239, by omega⟩

set_option maxHeartbeats 1600000 in
-- Check both marking positions and the inverse permutation for all 239 indices.
theorem swap_frame (i : Fin 239) : swapIndex (swapIndex i) = i ∧
    curve (swapIndex i) = curve i ∧ first (swapIndex i) = second i ∧
      second (swapIndex i) = first i := by
  revert i
  decide +kernel

theorem leading_swap (i : Fin 239) : leading (swapIndex i) = leading i := by
  obtain ⟨_, hc, ha, hb⟩ := swap_frame i
  rw [leading, hc, ha, hb]
  exact (SurfaceAncestorKey.eq_iff _ _).mpr ⟨rfl, rfl, Multiset.pair_comm _ _⟩

private theorem leading_inj {i j : Fin 239} (h : leading i = leading j) :
    i = j ∨ i = swapIndex j := by
  obtain ⟨_, hc, hm⟩ := (SurfaceAncestorKey.eq_iff _ _).mp h
  change curve i = curve j at hc
  change first i ::ₘ {second i} = first j ::ₘ {second j} at hm
  rcases Multiset.cons_eq_cons.mp hm with ⟨ha, hb⟩ | ⟨_, cs, ha, hb⟩
  · left
    apply injective
    rw [requests, requests, hc, ha, Multiset.singleton_inj.mp hb]
  · right
    apply injective
    obtain ⟨_, hc', ha', hb'⟩ := swap_frame j
    rw [requests, requests, hc', ha', hb', hc,
      ((Multiset.singleton_eq_cons_iff cs).mp ha).1,
      ((Multiset.singleton_eq_cons_iff cs).mp hb).1]

/-- A representative of each orbit under interchange of markings. -/
def representatives : Finset (Fin 239) := Finset.univ.filter fun i ↦ i ≤ swapIndex i

/-- Only the leading ancestor is shared. The two ordered transfers are retained separately. -/
def leadingKeys : Finset (SurfaceAncestorKey X) := representatives.image leading

theorem mem_leadingKeys (i : Fin 239) : leading i ∈ leadingKeys := by
  rcases le_total i (swapIndex i) with h | h
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · refine Finset.mem_image.mpr ⟨swapIndex i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, leading_swap i⟩
    rw [(swap_frame i).1]
    exact h

/-- The 239 ordered rows have precisely 123 distinct leading ancestor variables. -/
theorem card_leadingKeys : leadingKeys.card = 123 := by
  have hinj : Set.InjOn leading ↑representatives := by
    intro i hi j hj h
    rcases leading_inj h with h | h
    · exact h
    · subst i
      have h₁ := (Finset.mem_filter.mp hi).2
      rw [(swap_frame j).1] at h₁
      exact le_antisymm h₁ (Finset.mem_filter.mp hj).2
  rw [leadingKeys, Finset.card_image_of_injOn hinj]
  decide +kernel

end AxiomaticGW.GKM.F1Interior

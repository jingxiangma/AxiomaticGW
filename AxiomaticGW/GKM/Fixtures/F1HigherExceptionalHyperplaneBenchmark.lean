/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1ExceptionalHyperplanePairs
public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalHyperplane

/-! # Marked equations from hyperplane singletons in classes 3E and 4E on F₁

String and dilaton use the hyperplane singleton directly. The primary E equation
uses E · dE = -d and E H = 0. The primary H equation against a unit descendant
uses H · dE = 0 and H 1 = H. Both marking orders are included. These are ordinary
reconstruction certificates, independent of any localization replay.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1HigherExceptionalHyperplaneBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1HigherExceptionalHyperplane (X beta degree)

/-- String, dilaton, primary E and primary H, in either order. -/
def pair (b : Bool) (i : Fin 4) (rev : Bool) : SurfaceQuery X :=
  let k := degree b + 1
  let a : Fin 4 → SurfaceInsertion X × SurfaceInsertion X := ![
    (⟨.unit, 0⟩, ⟨.hyperplane, k + 1⟩),
    (⟨.unit, 1⟩, ⟨.hyperplane, k⟩),
    (⟨.exceptional 0, 0⟩, ⟨.hyperplane, k⟩),
    (⟨.hyperplane, 0⟩, ⟨.unit, k + 1⟩)]
  ⟨2, beta b, if rev then [(a i).2, (a i).1] else [(a i).1, (a i).2]⟩

/-- In each class, the singleton and eight ordered consequences. -/
def request (i : Bool × Option (Fin 4 × Bool)) : SurfaceQuery X :=
  match i.2 with
  | none => F1HigherExceptionalHyperplane.request i.1
  | some p => pair i.1 p.1 p.2

private theorem pair_value (b : Bool) (i : Fin 4) (rev : Bool) :
    markedPairValueWith?
      (singletonTable? (fun _ : Fin 1 ↦ F1HigherExceptionalHyperplane.request b) (fun _ ↦ 0))
      (pair b i rev) = some 0 := by
  cases b <;> fin_cases i <;> cases rev <;> decide +kernel

/-- Each marked reduction looks up only the proved singleton in the same class. -/
theorem accepted (i : Bool × Option (Fin 4 × Bool)) : CheckedDescendant 0 (request i) 0 := by
  rcases i with ⟨b, _ | ⟨j, r⟩⟩
  · exact .mixed (F1HigherExceptionalHyperplane.accepted b)
  · exact markedPairValueWith?_checked 0
      (singletonTable?_sound (requests := fun _ : Fin 1 ↦ F1HigherExceptionalHyperplane.request b)
        (values := fun _ ↦ 0) (fun _ ↦ F1HigherExceptionalHyperplane.accepted b))
      (pair_value b j r)

private theorem frame (i : Bool × Option (Fin 4 × Bool)) :
    FewMarkingQuery (request i) ∧ 2 < X.effective.energy (request i).beta ∧
      exceptionalPointQueryValue? (request i) = none ∧ zeroDivisorPair? (request i) = none ∧
      request i ∉ Finset.univ.image F1ExceptionalHyperplanePairs.request := by
  revert i
  unfold FewMarkingQuery
  decide +kernel

/-- Higher-energy candidates outside the previously checked point and divisor slices. -/
theorem not_mem_previous {q : SurfaceQuery .hirzebruchOne}
    (he : 2 < X.effective.energy q.beta) (hp : exceptionalPointQueryValue? q = none)
    (hz : zeroDivisorPair? q = none)
    (hprev : q ∉ Finset.univ.image F1ExceptionalHyperplanePairs.request) :
    q ∉ F1ExceptionalHyperplanePairs.covered := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_union.mp hm with hm | hm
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
  · exact hprev hm

/-- The new requests lie outside the energy-one and energy-two slices, exceptional point
support, the previously vanishing divisor pairs and the primary H pairs against H. -/
theorem disjoint :
    Disjoint F1ExceptionalHyperplanePairs.covered (Finset.univ.image request) := by
  apply Finset.disjoint_left.mpr
  intro q hm hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨_, he, hp, hz, hprev⟩ := frame j
  exact not_mem_previous he hp hz hprev hm

/-- The previous 267 rows together with both singletons and their ordered consequences. -/
def covered : Finset (SurfaceQuery X) :=
  F1ExceptionalHyperplanePairs.covered ∪ Finset.univ.image request

/-- All eighteen additional queries are distinct. -/
theorem card_added : (Finset.univ.image request).card = 18 := by decide +kernel

/-- Exactly 285 distinct requests have certificates in this F₁ frame. -/
theorem card_covered : covered.card = 285 := by
  rw [covered, Finset.card_union_of_disjoint disjoint,
    F1ExceptionalHyperplanePairs.card_covered, card_added]

/-- Every counted request has an ordinary certificate at its original class and markings. -/
theorem covered_checked {q : SurfaceQuery X} (h : q ∈ covered) :
    FewMarkingQuery q ∧ ∃ v, CheckedDescendant 0 q v := by
  rcases Finset.mem_union.mp h with h | h
  · exact F1ExceptionalHyperplanePairs.covered_checked h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(frame j).1, 0, accepted j⟩

/-- The remaining fixed F₁ benchmark has 371 ordered requests. -/
theorem card_remaining : (fewMarkingQueries .hirzebruchOne \ covered).card = 371 := by
  have hs : covered ⊆ fewMarkingQueries .hirzebruchOne :=
    fun q h ↦ (mem_fewMarkingQueries_iff q).mpr (covered_checked h).1
  rw [Finset.card_sdiff_of_subset hs, SurfaceGenusTwo.benchmark_sizes.2.1, card_covered]

end AxiomaticGW.GKM.F1HigherExceptionalHyperplaneBenchmark

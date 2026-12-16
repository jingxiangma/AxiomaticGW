/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinement
public import AxiomaticGW.GKM.GiventalRationalTailNested
public import AxiomaticGW.GKM.GiventalNodeFactorization

/-!
# Incidence of the formal refinement for a rational subtail

The two labelled graphs below are the input divisor and the separating cut used by
`GiventalRationalTailNested.subtail_right`. Whenever the main side has an old marking,
the three-region classification applies with the original ordering of the two sewing maps.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement
open GiventalNodeFactorization GiventalRationalTailNested GiventalRationalTailRestriction
open GiventalBoundaryType

variable {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U] {g : ℕ}
variable (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)

/-- The outer divisor, with its old markings transported to the labels used by the cut. -/
abbrev outerDivisor : DecoratedStableGraph (S ⊕ U) :=
  (bridge m (outerStable k X)).graph.relabel (ambientLabels e U)

/-- The prescribed ordered cut, with the inner rational tail on its second branch. -/
def innerBoundary [Nonempty X] : OrderedBoundary (S ⊕ U) :=
  let s := (StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X))
  GiventalCoincidentSplit.boundary (bridge s k).graph ((0 : Fin 1), 0)
    (fun (j : Fin 1) ↦ Subsingleton.elim j 0)

variable [Nonempty M] [Nonempty X]

/-- The geometric rational subtail has precisely the marked partition required by the
formal nested-incidence theorem. The interiors of the two tails carry their actual labels. -/
def rationalSubtail : Nested (outerDivisor m k e) (innerBoundary m k e) := by
  let q := ambientLabels e U
  let r : M ⊕ (X ⊕ U) → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  have hu : Nonempty U := by
    apply Fintype.card_pos_iff.mp
    have hs := k
    simp only [StableArity, Nat.mul_zero, zero_add, Fintype.card_option] at hs
    omega
  refine {
    outer := ((0 : Fin 1), 0)
    only := fun (j : Fin 1) ↦ Subsingleton.elim j 0
    split := (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)
    cut := (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)
    region := r ∘ q.symm
    onto := ?_
    inputRegion := ?_
    boundaryRegion := ?_ }
  · intro i
    obtain ⟨a⟩ := ‹Nonempty M›
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨u⟩ := hu
    have h (z) : (r ∘ q.symm) (q z) = r z := congrArg r (q.symm_apply_apply z)
    fin_cases i
    · exact ⟨_, h (.inl a)⟩
    · exact ⟨_, h (.inr (.inl x))⟩
    · exact ⟨_, h (.inr (.inr u))⟩
  · intro s
    obtain ⟨z, rfl⟩ := q.surjective s
    change (bridge m (outerStable k X)).graph.graph.legVertex (q.symm (q z)) =
      if r (q.symm (q z)) = 0 then (0 : Fin 2) else 1
    rw [q.symm_apply_apply]
    rcases z with a | x | u <;> rfl
  · intro s
    obtain ⟨z, rfl⟩ := q.surjective s
    change (innerBoundary m k e).graph.legVertex (q z) =
      if r (q.symm (q z)) = 2 then (1 : Fin 2) else 0
    rw [q.symm_apply_apply]
    rcases z with a | x | u <;> rfl

end AxiomaticGW.GKM.GiventalNestedRefinement

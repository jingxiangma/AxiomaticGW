/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSeparatingStabilizer

/-! # Symmetry factors for unoriented bridges of marked graphs

An old marking distinguishes one component of every separating cut.
Even when the two node powers agree, an automorphism fixing the edge
must fix its branches. Each bridge orbit thus carries the reciprocal
product of the automorphism orders of the decorated components.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalPrimitiveBridgeOrder

open MulAction GiventalNodeOrbits

variable {S : Type} [Fintype S] [Nonempty S]
    {G : DecoratedStableGraph S} {e : Fin G.graph.edgeCount}

/-- A surviving path from a branch to a fixed marking rules out branch exchange. -/
theorem not_exchangeable (P : G.graph.BridgePartition e) : ¬ Exchangeable G e := by
  intro h
  obtain ⟨a, he, hb⟩ := (exchangeable_iff G e).mp h
  obtain ⟨s⟩ := ‹Nonempty S›
  let b := P.side (G.graph.legVertex s)
  have path := a.graphIso.awayPath_map e ((P.same _ _).mpr (P.cut_side b))
  rw [he, a.graphIso.endpoint_comm, he, a.graphIso.legVertex_comm] at path
  have fixed : a.graphIso.branchEquiv e b = b :=
    (P.cut_side _).symm.trans ((P.same _ _).mp path)
  have noFixed : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 1 → ∀ i, σ i ≠ i := by decide +kernel
  exact noFixed _ hb b fixed

/-- The unoriented stabilizer has the full component product order with no extra two. -/
theorem unorientedOrder (P : G.graph.BridgePartition e) :
    Nat.card (stabilizer (Aut G) e) =
      (G.cutSeparating P 0).automorphismCount * (G.cutSeparating P 1).automorphismCount := by
  rw [GiventalSeparatingStabilizer.unorientedOrder P, if_neg (not_exchangeable P), one_mul]

open Classical in
/-- Replace the original graph denominator and the sum over labelled edges by
one contribution per unoriented bridge orbit with the two component denominators.
The summand is assumed to vanish wherever the complement stays connected. -/
theorem unoriented_cut_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : DecoratedStableGraph S) (f : Fin G.graph.edgeCount → M)
    (hinv : ∀ a : Aut G, ∀ j, f (a • j) = f j)
    (hoff : ∀ j, G.graph.ConnectedAway j → f j = 0) :
    (G.automorphismCount : ℚ)⁻¹ • ∑ j, f j =
      ∑ q : {q : orbitRel.Quotient (Aut G) (Fin G.graph.edgeCount) //
        ¬ G.graph.ConnectedAway q.out},
        let P := G.graph.bridgePartition q.val.out q.property
        (((G.cutSeparating P 0).automorphismCount : ℚ) *
          ((G.cutSeparating P 1).automorphismCount : ℚ))⁻¹ • f q.val.out := by
  classical
  rw [unoriented_sum G f hinv]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro q hq
    have h : G.graph.ConnectedAway q.out := by
      by_contra hc
      exact hq ⟨⟨q, hc⟩, rfl⟩
    rw [hoff _ h, smul_zero]
  · intro q
    rw [unorientedOrder (G.graph.bridgePartition q.val.out q.property), Nat.cast_mul]

end AxiomaticGW.GKM.GiventalPrimitiveBridgeOrder

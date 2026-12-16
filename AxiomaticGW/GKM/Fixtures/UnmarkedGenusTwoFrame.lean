/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame

/-! # The unmarked genus-two top frame

The raw pushforward columns use monomial kappa powers, unordered
edges and two labelled flags for each gluing operation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open TautologicalStratum

/-- The stability bound rules out three- and four-vertex graphs even
before the decoration search. -/
private theorem corpus :
    boundedStrata (Fin 0) 2 3 = (Finset.range 4).biUnion fun e ↦
      ({1, 2} : Finset ℕ).biUnion fun v ↦ strataAtSize (Fin 0) 2 3 v e := by
  ext x
  simp only [mem_boundedStrata, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨G, hg⟩ := x
      change G.codimension ≤ 3 → _
      intro hd
      have h := G.graph.vertexCount_add_two_le
      rw [hg, Fintype.card_fin] at h
      have hv := G.graph.vertexCount_pos
      exact ⟨G.graph.edgeCount, Nat.lt_succ_of_le (G.edgeCount_le_codimension.trans hd),
        G.graph.vertexCount, by omega, mk_mem_strataAtSize _ G hg hd⟩
  · rintro ⟨e, _, v, _, h⟩
    exact codimension_le_of_mem_strataAtSize _ _ _ _ _ _ h

set_option maxRecDepth 30000 in
/-- Exact count after identifying isomorphic decorated presentations. -/
theorem top_count :
    ((boundedStrata (Fin 0) 2 3).filter (fun x ↦ x.codimension = 3)).card = 24 := by
  simp only [corpus, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

end AxiomaticGW.GKM.UnmarkedGenusTwo

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeOrbits
public import AxiomaticGW.Tautological.SeparatingCut

/-! # Automorphism weights of a separating normalization

Fixing an oriented separating edge fixes each component of its complement and
each of the two new branch labels. Its stabilizer therefore splits as the product
of the decoration-preserving automorphism groups of the two components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalSeparatingStabilizer
open MulAction GiventalNodeOrbits StableGraphCode
variable {S : Type} [Fintype S] {G : DecoratedStableGraph S} {e : Fin G.graph.edgeCount}

private theorem restrict_fix_edge (a : stabilizer (Aut G) (e, (0 : Fin 2))) :
    a.val.graphIso.edgeEquiv e = e := congrArg Prod.fst a.property

private theorem restrict_fix_branch (a : stabilizer (Aut G) (e, (0 : Fin 2))) (b : Fin 2) :
    a.val.graphIso.branchEquiv e b = b := by
  have both : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 0 → ∀ i, σ i = i := by decide +kernel
  exact both _ (congrArg Prod.snd a.property) b

/-- An oriented edge stabilizer preserves each of the two path components. -/
theorem restrict_side (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (v : Fin G.graph.vertexCount) : P.side (a.val.graphIso.vertexEquiv v) = P.side v := by
  have p := a.val.graphIso.awayPath_map e ((P.same _ _).mpr (P.cut_side (P.side v)))
  rw [restrict_fix_edge a, a.val.graphIso.endpoint_comm, restrict_fix_edge a,
    restrict_fix_branch a] at p
  exact ((P.same _ _).mp p).symm.trans (P.cut_side (P.side v))

/-- The permutation of numbered vertices of one normalized component. -/
def restrictVertices (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) : Equiv.Perm (Fin (Fintype.card (P.Vertex b))) :=
  (P.vertices b).symm.trans
    ((a.val.graphIso.vertexEquiv.subtypeEquiv (p := fun v ↦ P.side v = b)
      (q := fun v ↦ P.side v = b) (fun v ↦ by rw [restrict_side P a v])).trans (P.vertices b))

private theorem restrictVertices_apply (P : G.graph.BridgePartition e)
    (a : stabilizer (Aut G) (e, (0 : Fin 2))) (b : Fin 2) (v) :
    ((P.vertices b).symm (restrictVertices P a b v)).val =
      a.val.graphIso.vertexEquiv ((P.vertices b).symm v).val := by
  simp only [restrictVertices, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The induced permutation of all surviving original edges. -/
def restrictSurvivors (a : stabilizer (Aut G) (e, (0 : Fin 2))) :
    Equiv.Perm {j : Fin G.graph.edgeCount // j ≠ e} :=
  a.val.graphIso.edgeEquiv.subtypeEquiv
    (p := fun j ↦ j ≠ e) (q := fun j ↦ j ≠ e) fun j ↦ by
    have h : a.val.graphIso.edgeEquiv j = e ↔ j = e := calc
      _ ↔ a.val.graphIso.edgeEquiv j = a.val.graphIso.edgeEquiv e := by rw [restrict_fix_edge a]
      _ ↔ _ := a.val.graphIso.edgeEquiv.injective.eq_iff
    exact not_congr h.symm

private theorem restricted_edge_side (P : G.graph.BridgePartition e)
    (a : stabilizer (Aut G) (e, (0 : Fin 2))) (j : {j : Fin G.graph.edgeCount // j ≠ e}) :
    P.side (G.graph.endpoint ((restrictSurvivors a) j).val 0) =
      P.side (G.graph.endpoint j.val 0) := by
  have he := P.edge_side _ ((restrictSurvivors a) j).property (a.val.graphIso.branchEquiv j.val 0)
  exact he.symm.trans ((congrArg P.side (a.val.graphIso.endpoint_comm j.val 0)).symm.trans
    (restrict_side P a _))

/-- The permutation of the surviving numbered edges of one normalized component. -/
def restrictEdges (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) : Equiv.Perm (Fin (Fintype.card (P.Edge b))) :=
  (P.edges b).symm.trans (((restrictSurvivors a).subtypeEquiv
    (p := fun j ↦ P.side (G.graph.endpoint j.val 0) = b)
    (q := fun j ↦ P.side (G.graph.endpoint j.val 0) = b)
    (fun j ↦ by rw [restricted_edge_side P a j])).trans (P.edges b))

private theorem restrictEdges_apply (P : G.graph.BridgePartition e)
    (a : stabilizer (Aut G) (e, (0 : Fin 2))) (b : Fin 2) (j) :
    ((P.edges b).symm (restrictEdges P a b j)).val.val =
      a.val.graphIso.edgeEquiv ((P.edges b).symm j).val.val := by
  simp only [restrictEdges, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Restrict a decorated automorphism fixing the ordered edge to one of its components. -/
def restrict (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) : Aut (G.cutSeparating P b) where
  graphIso := {
    vertexEquiv := restrictVertices P a b
    edgeEquiv := restrictEdges P a b
    branchEquiv := fun j ↦ a.val.graphIso.branchEquiv ((P.edges b).symm j).val.val
    legVertex_comm := by
      intro s
      apply Subtype.val_injective.comp (P.vertices b).symm.injective
      change ((P.vertices b).symm (restrictVertices P a b (P.vertices b (P.atMark b s)))).val =
        ((P.vertices b).symm (P.vertices b (P.atMark b s))).val
      rw [restrictVertices_apply, Equiv.symm_apply_apply]
      cases s with
      | none =>
        exact (a.val.graphIso.endpoint_comm e b).trans
          (by rw [restrict_fix_edge a, restrict_fix_branch a]; rfl)
      | some s => exact a.val.graphIso.legVertex_comm s.val
    endpoint_comm := by
      intro j i
      apply Subtype.val_injective.comp (P.vertices b).symm.injective
      change ((P.vertices b).symm (restrictVertices P a b (P.vertices b (P.atEdge b _ i)))).val =
        ((P.vertices b).symm (P.vertices b (P.atEdge b _ _))).val
      rw [restrictVertices_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      change a.val.graphIso.vertexEquiv (G.graph.endpoint ((P.edges b).symm j).val.val i) =
        G.graph.endpoint ((P.edges b).symm (restrictEdges P a b j)).val.val _
      rw [restrictEdges_apply]
      exact a.val.graphIso.endpoint_comm _ i
    genus_comm := by
      intro v
      change G.graph.genus ((P.vertices b).symm (restrictVertices P a b v)).val = _
      rw [restrictVertices_apply]
      exact a.val.graphIso.genus_comm _ }
  kappaPower_comm := by
    intro v n
    change G.kappaPower ((P.vertices b).symm (restrictVertices P a b v)).val n = _
    rw [restrictVertices_apply]
    exact a.val.kappaPower_comm _ n
  legPsiPower_comm := fun _ ↦ rfl
  halfEdgePsiPower_comm := by
    intro j i
    change G.halfEdgePsiPower ((P.edges b).symm (restrictEdges P a b j)).val.val _ = _
    rw [restrictEdges_apply]
    exact a.val.halfEdgePsiPower_comm _ i

/-- In the original numbering, the restricted vertex permutation is the given one. -/
theorem restrict_vertex (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) (v : Fin (G.cutSeparating P b).graph.vertexCount) :
    ((P.vertices b).symm ((restrict P a b).graphIso.vertexEquiv v)).val =
      a.val.graphIso.vertexEquiv ((P.vertices b).symm v).val := restrictVertices_apply P a b v

/-- In the original numbering, the restricted edge permutation is the given one. -/
theorem restrict_edge (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) (j : Fin (G.cutSeparating P b).graph.edgeCount) :
    ((P.edges b).symm ((restrict P a b).graphIso.edgeEquiv j)).val.val =
      a.val.graphIso.edgeEquiv ((P.edges b).symm j).val.val := restrictEdges_apply P a b j

/-- The cut keeps the branch permutation on each surviving edge in its original numbering. -/
theorem restrict_branch (P : G.graph.BridgePartition e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (b : Fin 2) (j : Fin (G.cutSeparating P b).graph.edgeCount) (i : Fin 2) :
    (restrict P a b).graphIso.branchEquiv j i =
      a.val.graphIso.branchEquiv ((P.edges b).symm j).val.val i := rfl

section
variable (P : G.graph.BridgePartition e) (a : (b : Fin 2) → Aut (G.cutSeparating P b))

/-- Glue the two decorated component automorphisms and transport back to the original labels.
The resulting automorphism fixes the cut edge and its ordered branches. -/
def extend : stabilizer (Aut G) (e, (0 : Fin 2)) := by
  let s := G.reglueSeparatingCut P
  let g := ((s.symm.trans ((a 0).separating (a 1))).trans s).unrelabel
  have last := P.edgeNumbering.symm_apply_eq.mpr P.edge_last.symm
  refine ⟨g, Prod.ext ?_ ?_⟩
  · change P.edgeNumbering (separatingEdgesEquiv _ _ (P.edgeNumbering.symm e)) = e
    erw [last, separatingEdgesEquiv_last]
    exact P.edge_last
  · change Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2)) (Equiv.refl _)
      (fun j ↦ Sum.elim (a 0).graphIso.branchEquiv (a 1).graphIso.branchEquiv
        (finSumFinEquiv.symm j)) (P.edgeNumbering.symm e) 0 = 0
    erw [last, Fin.lastCases_last]
    rfl

/-- On a component vertex, the extension acts by the given local vertex permutation. -/
theorem extend_vertex (b : Fin 2) (v : Fin (Fintype.card (P.Vertex b))) :
    (extend P a).val.graphIso.vertexEquiv ((P.vertices b).symm v).val =
      ((P.vertices b).symm ((a b).graphIso.vertexEquiv v)).val := by
  change P.vertexNumbering (separatingBlocksEquiv _ _
    (P.vertexNumbering.symm ((P.vertices b).symm v).val)) = _
  fin_cases b
  · erw [P.vertexNumbering.symm_apply_eq.mpr (P.vertex_left v).symm,
      separatingBlocksEquiv_left,
      P.vertex_left]
    rfl
  · erw [P.vertexNumbering.symm_apply_eq.mpr (P.vertex_right v).symm,
      separatingBlocksEquiv_right,
      P.vertex_right]
    rfl

/-- On a surviving edge, the extension acts by the given local edge permutation. -/
theorem extend_edge (b : Fin 2) (j : Fin (Fintype.card (P.Edge b))) :
    (extend P a).val.graphIso.edgeEquiv ((P.edges b).symm j).val.val =
      ((P.edges b).symm ((a b).graphIso.edgeEquiv j)).val.val := by
  change P.edgeNumbering (separatingEdgesEquiv _ _
    (P.edgeNumbering.symm ((P.edges b).symm j).val.val)) = _
  fin_cases b
  · erw [P.edgeNumbering.symm_apply_eq.mpr (P.edge_left j).symm,
      separatingEdgesEquiv_left,
      P.edge_left]
    rfl
  · erw [P.edgeNumbering.symm_apply_eq.mpr (P.edge_right j).symm,
      separatingEdgesEquiv_right,
      P.edge_right]
    rfl

/-- On a surviving flag, the extension uses its local branch permutation. -/
theorem extend_branch (b : Fin 2) (j : Fin (Fintype.card (P.Edge b))) (i : Fin 2) :
    (extend P a).val.graphIso.branchEquiv ((P.edges b).symm j).val.val i =
      (a b).graphIso.branchEquiv j i := by
  change Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2)) (Equiv.refl _)
    (fun j ↦ Sum.elim (a 0).graphIso.branchEquiv (a 1).graphIso.branchEquiv
      (finSumFinEquiv.symm j)) (P.edgeNumbering.symm ((P.edges b).symm j).val.val) i = _
  fin_cases b
  · erw [P.edgeNumbering.symm_apply_eq.mpr (P.edge_left j).symm,
      Fin.lastCases_castSucc, Equiv.symm_apply_apply]
    rfl
  · erw [P.edgeNumbering.symm_apply_eq.mpr (P.edge_right j).symm,
      Fin.lastCases_castSucc, Equiv.symm_apply_apply]
    rfl

end

private theorem all_vertices (P : G.graph.BridgePartition e) (v : Fin G.graph.vertexCount) :
    ∃ b w, v = ((P.vertices b).symm w).val :=
  ⟨P.side v, P.vertices _ ⟨v, rfl⟩,
    congrArg Subtype.val ((P.vertices _).symm_apply_apply ⟨v, rfl⟩).symm⟩

private theorem all_edges (P : G.graph.BridgePartition e) (j : Fin G.graph.edgeCount) :
    j = e ∨ ∃ b k, j = ((P.edges b).symm k).val.val := by
  by_cases hj : j = e
  · exact Or.inl hj
  · let b := P.side (G.graph.endpoint j 0)
    let k : P.Edge b := ⟨⟨j, hj⟩, rfl⟩
    exact Or.inr ⟨b, P.edges b k,
      congrArg (fun l : P.Edge b ↦ l.val.val) ((P.edges b).symm_apply_apply k).symm⟩

/-- Restriction to the two labelled components is a group equivalence. -/
def componentEquiv (P : G.graph.BridgePartition e) :
    stabilizer (Aut G) (e, (0 : Fin 2)) ≃* ((b : Fin 2) → Aut (G.cutSeparating P b)) where
  toFun := restrict P
  invFun := extend P
  left_inv a := by
    apply Subtype.ext
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · apply Equiv.ext
      intro v
      obtain ⟨b, w, rfl⟩ := all_vertices P v
      exact (extend_vertex P _ b w).trans (restrict_vertex P a b w)
    · apply Equiv.ext
      intro j
      rcases all_edges P j with hj | ⟨b, k, rfl⟩
      · subst j
        exact (restrict_fix_edge _).trans (restrict_fix_edge a).symm
      · exact (extend_edge P _ b k).trans (restrict_edge P a b k)
    · funext j
      apply Equiv.ext
      intro i
      rcases all_edges P j with hj | ⟨b, k, rfl⟩
      · subst j
        exact (restrict_fix_branch _ i).trans (restrict_fix_branch a i).symm
      · exact (extend_branch P _ b k i).trans (restrict_branch P a b k i)
  right_inv a := by
    funext b
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · apply Equiv.ext
      intro v
      apply (P.vertices b).symm.injective
      exact Subtype.ext ((restrict_vertex P _ b v).trans (extend_vertex P a b v))
    · apply Equiv.ext
      intro j
      apply (P.edges b).symm.injective
      exact Subtype.ext (Subtype.ext ((restrict_edge P _ b j).trans (extend_edge P a b j)))
    · funext j
      apply Equiv.ext
      intro i
      exact (restrict_branch P _ b j i).trans (extend_branch P a b j i)
  map_mul' a c := by
    funext b
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · apply Equiv.ext
      intro v
      apply (P.vertices b).symm.injective
      apply Subtype.ext
      change ((P.vertices b).symm ((restrict P (a * c) b).graphIso.vertexEquiv v)).val =
        ((P.vertices b).symm ((restrict P a b).graphIso.vertexEquiv
          ((restrict P c b).graphIso.vertexEquiv v))).val
      rw [restrict_vertex, restrict_vertex, restrict_vertex]
      rfl
    · apply Equiv.ext
      intro j
      apply (P.edges b).symm.injective
      apply Subtype.ext
      apply Subtype.ext
      change ((P.edges b).symm ((restrict P (a * c) b).graphIso.edgeEquiv j)).val.val =
        ((P.edges b).symm ((restrict P a b).graphIso.edgeEquiv
          ((restrict P c b).graphIso.edgeEquiv j))).val.val
      rw [restrict_edge, restrict_edge, restrict_edge]
      rfl
    · funext j
      apply Equiv.ext
      intro i
      change (restrict P (a * c) b).graphIso.branchEquiv j i =
        (restrict P a b).graphIso.branchEquiv ((restrict P c b).graphIso.edgeEquiv j)
          ((restrict P c b).graphIso.branchEquiv j i)
      rw [restrict_branch, restrict_branch, restrict_branch, restrict_edge]
      rfl

/-- The automorphisms fixing the oriented bridge split as the product of the
automorphism groups of its two decorated components. -/
def cutEquiv (P : G.graph.BridgePartition e) :
    stabilizer (Aut G) (e, (0 : Fin 2)) ≃*
      Aut (G.cutSeparating P 0) × Aut (G.cutSeparating P 1) :=
  (componentEquiv P).trans
    { piFinTwoEquiv (fun b ↦ Aut (G.cutSeparating P b)) with map_mul' := fun _ _ ↦ rfl }

/-- With either endpoint distinguished individually, no permutation exchanging
the two components contributes to the automorphism multiplicity. -/
theorem orientedOrder (P : G.graph.BridgePartition e) :
    Nat.card (stabilizer (Aut G) (e, (0 : Fin 2))) =
      (G.cutSeparating P 0).automorphismCount * (G.cutSeparating P 1).automorphismCount := by
  rw [Nat.card_congr (cutEquiv P).toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, DecoratedStableGraph.automorphismCount_eq_card,
    DecoratedStableGraph.automorphismCount_eq_card]

/-- Either orientation of the node gives the same ordered product of component orders. -/
theorem flagOrder (P : G.graph.BridgePartition e) (b : Fin 2) :
    Nat.card (stabilizer (Aut G) (e, b)) =
      (G.cutSeparating P 0).automorphismCount * (G.cutSeparating P 1).automorphismCount := by
  fin_cases b
  · exact orientedOrder P
  · change Nat.card (stabilizer (Aut G) (e, (1 : Fin 2))) = _
    rw [← flag_stabilizers_eq G e]
    exact orientedOrder P

open Classical in
/-- If an automorphism exchanges the two branches, forgetting their order
doubles the product multiplicity. Otherwise the product is unchanged. -/
theorem unorientedOrder (P : G.graph.BridgePartition e) :
    Nat.card (stabilizer (Aut G) e) = (if Exchangeable G e then 2 else 1) *
      ((G.cutSeparating P 0).automorphismCount * (G.cutSeparating P 1).automorphismCount) := by
  rw [edge_stabilizer_order, orientedOrder P]

open Classical in
/-- Every oriented separating flag orbit contributes its invariant weight divided by
the product of automorphism orders of the two actual decorated cut components. -/
theorem oriented_cut_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : DecoratedStableGraph S) (f : Flag G → M)
    (hinv : ∀ a : Aut G, ∀ t, f (a • t) = f t) :
    (G.automorphismCount : ℚ)⁻¹ • (∑ t : Flag G with ¬ G.graph.ConnectedAway t.1, f t) =
      ∑ q : {q : orbitRel.Quotient (Aut G) (Flag G) // ¬ G.graph.ConnectedAway q.out.1},
        let P := G.graph.bridgePartition q.val.out.1 q.property
        (((G.cutSeparating P 0).automorphismCount : ℚ) *
          ((G.cutSeparating P 1).automorphismCount : ℚ))⁻¹ • f q.val.out := by
  classical
  let w (t : Flag G) := if ¬ G.graph.ConnectedAway t.1 then f t else 0
  have hw (a : Aut G) (t : Flag G) : w (a • t) = w t := by
    have hc : G.graph.ConnectedAway (a • t).1 ↔ G.graph.ConnectedAway t.1 :=
      (a.graphIso.connectedAway_iff t.1).symm
    simp only [w, hc, hinv a t]
  rw [Finset.sum_filter, oriented_sum G w hw]
  let eligible (q : orbitRel.Quotient (Aut G) (Flag G)) := ¬ G.graph.ConnectedAway q.out.1
  let weight (q : orbitRel.Quotient (Aut G) (Flag G)) :=
    (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out
  calc
    _ = ∑ q with eligible q, weight q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : eligible q
      · simp only [w, if_pos hq, if_pos (show ¬ G.graph.ConnectedAway q.out.1 from hq), weight]
      · simp only [w, if_neg hq, if_neg (show ¬ ¬ G.graph.ConnectedAway q.out.1 from hq),
          smul_zero]
    _ = ∑ q : {q // eligible q}, weight q.val :=
      Finset.sum_subtype _ (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        weight
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      let P := G.graph.bridgePartition q.val.out.1 q.property
      change (Nat.card (stabilizer (Aut G) q.val.out) : ℚ)⁻¹ • f q.val.out = _
      have h := flagOrder P q.val.out.2
      rw [show Nat.card (stabilizer (Aut G) q.val.out) = _ from h, Nat.cast_mul]

end AxiomaticGW.GKM.GiventalSeparatingStabilizer

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.SeparatingCut
import AxiomaticGW.GKM.GiventalPrimitiveColor

/-! # Cutting the distinguished edge of a separating gluing

The vertex blocks determine the sides for every bridge partition. Cutting at the
last edge recovers the ordered input graphs, including both node cotangent
powers, after identifying the retained markings with their source labels.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBridgeGluing
open StableGraphCode

variable {S T : Type} [Fintype S] [Fintype T]
    (L : DecoratedStableGraph (Option S)) (R : DecoratedStableGraph (Option T))

private def block : Fin (L.separating R).graph.vertexCount → Fin 2 :=
  fun v ↦ Sum.elim (fun _ : Fin L.graph.vertexCount ↦ 0)
    (fun _ : Fin R.graph.vertexCount ↦ 1) (finSumFinEquiv.symm v)

/-- Each old left flag still reaches its original vertex in the left block. -/
theorem endpoint_left (j : Fin L.graph.edgeCount) (b : Fin 2) :
    (L.separating R).graph.endpoint (finSumFinEquiv (.inl j)).castSucc b =
      finSumFinEquiv (.inl (L.graph.endpoint j b)) := by
  simp only [DecoratedStableGraph.separating, StableGraphCode.separating, separatingEndpoint,
    Fin.lastCases_castSucc, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Each old right flag still reaches its original vertex in the right block. -/
theorem endpoint_right (j : Fin R.graph.edgeCount) (b : Fin 2) :
    (L.separating R).graph.endpoint (finSumFinEquiv (.inr j)).castSucc b =
      finSumFinEquiv (.inr (R.graph.endpoint j b)) := by
  simp only [DecoratedStableGraph.separating, StableGraphCode.separating, separatingEndpoint,
    Fin.lastCases_castSucc, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem block_away :
    GiventalPrimitiveColor.Away (L.separating R).graph (Fin.last _) (block L R) := by
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
  · rw [endpoint_left, endpoint_left]
    simp only [block, Equiv.symm_apply_apply, Sum.elim_inl]
  · rw [endpoint_right, endpoint_right]
    simp only [block, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem block_last (b : Fin 2) :
    block L R ((L.separating R).graph.endpoint (Fin.last _) b) = b := by
  change block L R (separatingEndpoint L.graph R.graph (Fin.last _) b) = b
  rw [separatingEndpoint, Fin.lastCases_last]
  fin_cases b
  · change block L R (finSumFinEquiv (.inl (L.graph.legVertex none))) = 0
    simp only [block, Equiv.symm_apply_apply, Sum.elim_inl]
  · change block L R (finSumFinEquiv (.inr (R.graph.legVertex none))) = 1
    simp only [block, Equiv.symm_apply_apply, Sum.elim_inr]

/-- The edge joining the two distinguished legs is a bridge. -/
theorem separating : ¬ (L.separating R).graph.ConnectedAway (Fin.last _) := by
  intro h
  have eqn := (block_away L R).of_path
    (h ((L.separating R).graph.endpoint (Fin.last _) 0)
      ((L.separating R).graph.endpoint (Fin.last _) 1))
  rw [block_last, block_last] at eqn
  exact Fin.zero_ne_one eqn

variable (P : (L.separating R).graph.BridgePartition (Fin.last _))

private theorem side_eq (v : Fin (L.separating R).graph.vertexCount) :
    P.side v = block L R v :=
  (block_last L R (P.side v)).symm.trans
    ((block_away L R).of_path ((P.same _ v).mpr (P.cut_side _)))

/-- Vertices in the left block lie on the branch-zero component. -/
theorem side_left (v : Fin L.graph.vertexCount) :
    P.side (finSumFinEquiv (.inl v)) = 0 := by
  rw [side_eq]
  simp only [block, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Vertices in the right block lie on the branch-one component. -/
theorem side_right (v : Fin R.graph.vertexCount) :
    P.side (finSumFinEquiv (.inr v)) = 1 := by
  rw [side_eq]
  simp only [block, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Restrict a two-block presentation to one fiber. We use this for markings,
vertices and surviving edges, including empty blocks. -/
def fiber {A B X : Type} (f : X → Fin 2) (b : Fin 2) (e : A ⊕ B ≃ X)
    (ha : ∀ x, f (e (.inl x)) = b) (hb : ∀ y, f (e (.inr y)) ≠ b) :
    A ≃ {x // f x = b} :=
  Equiv.ofBijective (fun x ↦ ⟨e (.inl x), ha x⟩) <| by
    constructor
    · intro x y h
      exact Sum.inl.inj (e.injective (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      obtain ⟨x | y, rfl⟩ := e.surjective z
      · exact ⟨x, rfl⟩
      · exact (hb y hz).elim

/-- The retained labels on branch zero correspond to the left external labels. -/
def leftLabels : P.Mark 0 ≃ S :=
  (fiber (fun s ↦ P.side ((L.separating R).graph.legVertex s)) 0 (Equiv.refl (S ⊕ T))
    (fun s ↦ side_left L R P (L.graph.legVertex (some s)))
    (fun t h ↦ Fin.zero_ne_one (h.symm.trans
      (side_right L R P (R.graph.legVertex (some t)))))).symm

/-- The retained labels on branch one correspond to the right external labels. -/
def rightLabels : P.Mark 1 ≃ T :=
  (fiber (fun s ↦ P.side ((L.separating R).graph.legVertex s)) 1 (Equiv.sumComm T S)
    (fun t ↦ side_right L R P (R.graph.legVertex (some t)))
    (fun s h ↦ Fin.zero_ne_one ((side_left L R P (L.graph.legVertex (some s))).symm.trans
      h))).symm

theorem leftLabels_symm (s : S) : ((leftLabels L R P).symm s).val = Sum.inl s := rfl

theorem rightLabels_symm (t : T) : ((rightLabels L R P).symm t).val = Sum.inr t := rfl

/-- Original left vertices identify the entire branch-zero vertex fiber. -/
def leftVertices : Fin L.graph.vertexCount ≃ P.Vertex 0 :=
  fiber P.side 0 finSumFinEquiv (side_left L R P)
    (fun w h ↦ Fin.zero_ne_one (h.symm.trans (side_right L R P w)))

/-- Original right vertices identify the entire branch-one vertex fiber. -/
def rightVertices : Fin R.graph.vertexCount ≃ P.Vertex 1 :=
  fiber P.side 1 ((Equiv.sumComm _ _).trans finSumFinEquiv) (side_right L R P)
    (fun v h ↦ Fin.zero_ne_one ((side_left L R P v).symm.trans h))

/-- Number the surviving edges by the disjoint union of the input edge sets. -/
def oldEdges : Fin L.graph.edgeCount ⊕ Fin R.graph.edgeCount ≃
    {j : Fin (L.separating R).graph.edgeCount // j ≠ Fin.last _} :=
  finSumFinEquiv.trans (finSuccAboveEquiv (Fin.last _))

theorem oldEdges_val (j : Fin L.graph.edgeCount ⊕ Fin R.graph.edgeCount) :
    (oldEdges L R j).val = (finSumFinEquiv j).castSucc :=
  Fin.succAbove_last_apply _

theorem old_left (j : Fin L.graph.edgeCount) :
    P.side ((L.separating R).graph.endpoint (oldEdges L R (.inl j)).val 0) = 0 := by
  rw [oldEdges_val, endpoint_left, side_left]

theorem old_right (j : Fin R.graph.edgeCount) :
    P.side ((L.separating R).graph.endpoint (oldEdges L R (.inr j)).val 0) = 1 := by
  rw [oldEdges_val, endpoint_right, side_right]

/-- Branch zero retains exactly the original left edges. -/
def leftEdges : Fin L.graph.edgeCount ≃ P.Edge 0 :=
  fiber (fun j ↦ P.side ((L.separating R).graph.endpoint j.val 0)) 0 (oldEdges L R)
    (old_left L R P) (fun j h ↦ Fin.zero_ne_one (h.symm.trans (old_right L R P j)))

/-- Branch one retains exactly the original right edges. -/
def rightEdges : Fin R.graph.edgeCount ≃ P.Edge 1 :=
  fiber (fun j ↦ P.side ((L.separating R).graph.endpoint j.val 0)) 1
    ((Equiv.sumComm _ _).trans (oldEdges L R)) (old_right L R P)
    (fun j h ↦ Fin.zero_ne_one ((old_left L R P j).symm.trans h))

/-- An identification with a cut component can be checked on the original
incidences and decorations, independently of the finite numbering of the cut.
Here the edge bijection keeps the order of each pair of surviving flags. -/
def componentIso {U V : Type} [Fintype U] [Fintype V]
    (G : DecoratedStableGraph U) {e : Fin G.graph.edgeCount}
    (Q : G.graph.BridgePartition e) (b : Fin 2) (A : DecoratedStableGraph (Option V))
    (M : Q.Mark b ≃ V) (W : Fin A.graph.vertexCount ≃ Q.Vertex b)
    (E : Fin A.graph.edgeCount ≃ Q.Edge b)
    (legs : ∀ s, (W (A.graph.legVertex s)).val = (Q.atMark b (M.optionCongr.symm s)).val)
    (endpoints : ∀ j i, (W (A.graph.endpoint j i)).val = G.graph.endpoint (E j).val.val i)
    (genera : ∀ v, G.graph.genus (W v).val = A.graph.genus v)
    (kappa : ∀ v, G.kappaPower (W v).val = A.kappaPower v)
    (legPsi : ∀ s, (G.cutSeparating Q b).legPsiPower (M.optionCongr.symm s) = A.legPsiPower s)
    (halfPsi : ∀ j, G.halfEdgePsiPower (E j).val.val = A.halfEdgePsiPower j) :
    A.Iso ((G.cutSeparating Q b).relabel M.optionCongr) where
  graphIso := {
    vertexEquiv := W.trans (Q.vertices b)
    edgeEquiv := E.trans (Q.edges b)
    branchEquiv := fun _ ↦ Equiv.refl _
    legVertex_comm := fun s ↦ congrArg (Q.vertices b) (Subtype.ext (legs s))
    endpoint_comm := by
      intro j i
      change Q.vertices b (W (A.graph.endpoint j i)) =
        Q.vertices b (Q.atEdge b ((Q.edges b).symm (Q.edges b (E j))) i)
      rw [Equiv.symm_apply_apply]
      exact congrArg (Q.vertices b) (Subtype.ext (endpoints j i))
    genus_comm := by
      intro v
      change G.graph.genus ((Q.vertices b).symm (Q.vertices b (W v))).val = _
      rw [Equiv.symm_apply_apply, genera] }
  kappaPower_comm := by
    intro v i
    change G.kappaPower ((Q.vertices b).symm (Q.vertices b (W v))).val i = _
    rw [Equiv.symm_apply_apply, kappa]
  legPsiPower_comm := legPsi
  halfEdgePsiPower_comm := by
    intro j i
    change G.halfEdgePsiPower ((Q.edges b).symm (Q.edges b (E j))).val.val i = _
    rw [Equiv.symm_apply_apply, halfPsi]

/-- The left cut graph with its original labels recovers the left input.
The exposed half-edge is the original distinguished marking. -/
def leftIso :
    L.Iso (((L.separating R).cutSeparating P 0).relabel (leftLabels L R P).optionCongr) := by
  refine componentIso (L.separating R) P 0 L (leftLabels L R P) (leftVertices L R P)
    (leftEdges L R P) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | s)
    · change finSumFinEquiv (.inl (L.graph.legVertex none)) =
        separatingEndpoint L.graph R.graph (Fin.last _) 0
      rw [separatingEndpoint, Fin.lastCases_last]
      rfl
    · rfl
  · intro j a
    change finSumFinEquiv (.inl (L.graph.endpoint j a)) =
      (L.separating R).graph.endpoint (oldEdges L R (.inl j)).val a
    rw [oldEdges_val, endpoint_left]
  · intro v
    change Sum.elim L.graph.genus R.graph.genus
      (finSumFinEquiv.symm (finSumFinEquiv (.inl v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro v
    change Sum.elim L.kappaPower R.kappaPower
      (finSumFinEquiv.symm (finSumFinEquiv (.inl v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro (_ | s)
    · exact L.separating_halfEdgePsi_last_zero R
    · rfl
  · intro j
    change (L.separating R).halfEdgePsiPower (oldEdges L R (.inl j)).val = _
    rw [oldEdges_val]
    exact funext (L.separating_halfEdgePsi_left R j)

/-- The right cut graph with its original labels recovers the right input.
The exposed half-edge is the original distinguished marking. -/
def rightIso :
    R.Iso (((L.separating R).cutSeparating P 1).relabel (rightLabels L R P).optionCongr) := by
  refine componentIso (L.separating R) P 1 R (rightLabels L R P) (rightVertices L R P)
    (rightEdges L R P) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | s)
    · change finSumFinEquiv (.inr (R.graph.legVertex none)) =
        separatingEndpoint L.graph R.graph (Fin.last _) 1
      rw [separatingEndpoint, Fin.lastCases_last]
      rfl
    · rfl
  · intro j a
    change finSumFinEquiv (.inr (R.graph.endpoint j a)) =
      (L.separating R).graph.endpoint (oldEdges L R (.inr j)).val a
    rw [oldEdges_val, endpoint_right]
  · intro v
    change Sum.elim L.graph.genus R.graph.genus
      (finSumFinEquiv.symm (finSumFinEquiv (.inr v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro v
    change Sum.elim L.kappaPower R.kappaPower
      (finSumFinEquiv.symm (finSumFinEquiv (.inr v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro (_ | s)
    · exact L.separating_halfEdgePsi_last_one R
    · rfl
  · intro j
    change (L.separating R).halfEdgePsiPower (oldEdges L R (.inr j)).val = _
    rw [oldEdges_val]
    exact funext (L.separating_halfEdgePsi_right R j)

end AxiomaticGW.GKM.GiventalBridgeGluing

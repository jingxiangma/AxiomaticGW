/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.Relabel
public import AxiomaticGW.Tautological.SeparatingGluing

/-! # Reordering the components of a marked separating edge

Exchanging the two components interchanges their vertex and edge blocks and
reverses the branches of the appended edge. Relabelling the old markings
preserves all edge and branch indices. Both operations retain the marked edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBridgeSwap

open StableGraphCode

/-- Swap the old edge blocks and preserve the new final edge. -/
def edges (m n : ℕ) : Fin (m + n + 1) ≃ Fin (n + m + 1) :=
  (finSuccEquivLast.trans finAddFlip.optionCongr).trans finSuccEquivLast.symm

private theorem edges_last (m n : ℕ) : edges m n (Fin.last (m + n)) = Fin.last (n + m) := by
  simp only [edges, Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
    Option.map_none, finSuccEquivLast_symm_none]

private theorem edges_castSucc {m n : ℕ} (e : Fin (m + n)) :
    edges m n e.castSucc = (finAddFlip e).castSucc := by
  simp only [edges, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
    Option.map_some, finSuccEquivLast_symm_some]

private theorem flip_left {m n : ℕ} (v : Fin m) :
    finAddFlip (finSumFinEquiv (.inl v) : Fin (m + n)) = finSumFinEquiv (.inr v) :=
  finAddFlip_apply_castAdd v n

private theorem flip_right {m n : ℕ} (v : Fin n) :
    finAddFlip (finSumFinEquiv (.inr v) : Fin (m + n)) = finSumFinEquiv (.inl v) :=
  finAddFlip_apply_natAdd v m

variable {S T : Type} [Fintype S] [Fintype T]
    (L : DecoratedStableGraph (Option S)) (R : DecoratedStableGraph (Option T))

/-- Exchange the two ordered components, restoring the original external labels. -/
def swap : ((R.separating L).relabel (Equiv.sumComm T S)).Iso (L.separating R) where
  graphIso := {
    vertexEquiv := finAddFlip
    edgeEquiv := edges R.graph.edgeCount L.graph.edgeCount
    branchEquiv := Fin.lastCases (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _)
    legVertex_comm := by
      rintro (s | t)
      · exact flip_right (L.graph.legVertex (some s))
      · exact flip_left (R.graph.legVertex (some t))
    endpoint_comm := by
      intro e i
      change finAddFlip (separatingEndpoint R.graph L.graph e i) =
        separatingEndpoint L.graph R.graph (edges _ _ e)
          (Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
            (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _) e i)
      cases e using Fin.lastCases with
      | last =>
        simp only [edges_last, separatingEndpoint, Fin.lastCases_last]
        fin_cases i
        · exact flip_left (R.graph.legVertex none)
        · exact flip_right (L.graph.legVertex none)
      | cast e =>
        obtain ⟨e | e, rfl⟩ := finSumFinEquiv.surjective e
        all_goals simp only [edges_castSucc, separatingEndpoint, Fin.lastCases_castSucc,
          Equiv.refl_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, flip_left,
          flip_right]
    genus_comm := by
      intro v
      change Sum.elim L.graph.genus R.graph.genus (finSumFinEquiv.symm (finAddFlip v)) =
        Sum.elim R.graph.genus L.graph.genus (finSumFinEquiv.symm v)
      obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
      all_goals simp only [flip_left, flip_right, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr] }
  kappaPower_comm := by
    intro v i
    change Sum.elim L.kappaPower R.kappaPower (finSumFinEquiv.symm (finAddFlip v)) i =
      Sum.elim R.kappaPower L.kappaPower (finSumFinEquiv.symm v) i
    obtain ⟨v | v, rfl⟩ := finSumFinEquiv.surjective v
    all_goals simp only [flip_left, flip_right, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
  legPsiPower_comm := by rintro (s | t) <;> rfl
  halfEdgePsiPower_comm := by
    intro e i
    change (L.separating R).halfEdgePsiPower (edges _ _ e)
      (Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
        (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _) e i) = (R.separating L).halfEdgePsiPower e i
    cases e using Fin.lastCases with
    | last =>
      rw [edges_last, Fin.lastCases_last]
      fin_cases i
      · exact (L.separating_halfEdgePsi_last_one R).trans
          (R.separating_halfEdgePsi_last_zero L).symm
      · exact (L.separating_halfEdgePsi_last_zero R).trans
          (R.separating_halfEdgePsi_last_one L).symm
    | cast e =>
      obtain ⟨e | e, rfl⟩ := finSumFinEquiv.surjective e
      all_goals simp only [edges_castSucc, flip_left, flip_right, Fin.lastCases_castSucc,
        Equiv.refl_apply, DecoratedStableGraph.separating_halfEdgePsi_left,
        DecoratedStableGraph.separating_halfEdgePsi_right]

/-- The marked edge of the reverse gluing is the marked edge of the original gluing. -/
theorem edge_last :
    (swap L R).graphIso.edgeEquiv (Fin.last (R.graph.edgeCount + L.graph.edgeCount)) =
      Fin.last (L.graph.edgeCount + R.graph.edgeCount) :=
  edges_last _ _

variable {S' T' : Type} [Fintype S'] [Fintype T'] (a : S ≃ S') (b : T ≃ T')

/-- Transporting the old markings of each component commutes with gluing the node. -/
def relabel :
    ((L.relabel a.optionCongr).separating (R.relabel b.optionCongr)).Iso
      ((L.separating R).relabel (a.sumCongr b)) where
  graphIso := {
    vertexEquiv := Equiv.refl _
    edgeEquiv := Equiv.refl _
    branchEquiv := fun _ ↦ Equiv.refl _
    legVertex_comm := by rintro (s | t) <;> rfl
    endpoint_comm := fun _ _ ↦ rfl
    genus_comm := fun _ ↦ rfl }
  kappaPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := by rintro (s | t) <;> rfl
  halfEdgePsiPower_comm := fun _ _ ↦ rfl

/-- Relabelling commutes with choosing the appended separating edge. -/
theorem relabel_edge_last :
    (relabel L R a b).graphIso.edgeEquiv (Fin.last (L.graph.edgeCount + R.graph.edgeCount)) =
      Fin.last (L.graph.edgeCount + R.graph.edgeCount) := rfl

end AxiomaticGW.GKM.GiventalBridgeSwap

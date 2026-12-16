/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.SeparatingCut

/-! # Transport of the two decorated components of a separating cut

The branch permutation of the distinguished edge determines the order of
the two components after transport. Old markings keep their original labels.
The exposed branch is the new marking on its component, including its power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBridgeTransport

variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} (φ : G.Iso H)
    {e : Fin G.graph.edgeCount} (P : G.graph.BridgePartition e)
    (Q : H.graph.BridgePartition (φ.graphIso.edgeEquiv e)) (b : Fin 2)

local notation "σ" => φ.graphIso.branchEquiv e

/-- A surviving path from the branch of a vertex transports to a path
from the corresponding branch in the target graph. -/
theorem side (v : Fin G.graph.vertexCount) :
    Q.side (φ.graphIso.vertexEquiv v) = σ (P.side v) := by
  have h := φ.graphIso.awayPath_map e ((P.same _ v).mpr (P.cut_side (P.side v)))
  rw [φ.graphIso.endpoint_comm] at h
  exact ((Q.same _ _).mp h).symm.trans (Q.cut_side _)

/-- The old label is unchanged. Only its side membership is transported. -/
def labels : P.Mark b ≃ Q.Mark (σ b) :=
  Equiv.subtypeEquivRight fun s ↦ by
    rw [← φ.graphIso.legVertex_comm, side φ P Q, Equiv.apply_eq_iff_eq]

/-- The induced permutation between the vertex numberings of the two cuts. -/
def vertices : Fin (Fintype.card (P.Vertex b)) ≃ Fin (Fintype.card (Q.Vertex (σ b))) :=
  (P.vertices b).symm.trans ((φ.graphIso.vertexEquiv.subtypeEquiv
    (fun v ↦ by rw [side φ P Q, Equiv.apply_eq_iff_eq])).trans (Q.vertices _))

private theorem vertices_apply (v) :
    ((Q.vertices _).symm (vertices φ P Q b v)).val =
      φ.graphIso.vertexEquiv ((P.vertices b).symm v).val := by
  simp only [vertices, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The surviving edges on a side are transported independently of the
permutation of their two flags. -/
def edges : Fin (Fintype.card (P.Edge b)) ≃ Fin (Fintype.card (Q.Edge (σ b))) :=
  let keep : {j : Fin G.graph.edgeCount // j ≠ e} ≃
      {j : Fin H.graph.edgeCount // j ≠ φ.graphIso.edgeEquiv e} :=
    φ.graphIso.edgeEquiv.subtypeEquiv fun _ ↦ not_congr φ.graphIso.edgeEquiv.injective.eq_iff.symm
  (P.edges b).symm.trans ((keep.subtypeEquiv (fun j ↦ by
    have h := Q.edge_side (φ.graphIso.edgeEquiv j.val)
      (φ.graphIso.edgeEquiv.injective.ne j.property) (φ.graphIso.branchEquiv j.val 0)
    rw [← Equiv.apply_eq_iff_eq σ, ← side φ P Q, φ.graphIso.endpoint_comm, h]
    rfl)).trans (Q.edges _))

private theorem edges_apply (j) :
    ((Q.edges _).symm (edges φ P Q b j)).val.val =
      φ.graphIso.edgeEquiv ((P.edges b).symm j).val.val := by
  simp only [edges, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Restriction of the original isomorphism to the component containing flag b.
The relabelling fixes the new marking and preserves every old label. -/
def componentIso :
    ((G.cutSeparating P b).relabel (labels φ P Q b).optionCongr).Iso
      (H.cutSeparating Q (σ b)) where
  graphIso := {
    vertexEquiv := vertices φ P Q b
    edgeEquiv := edges φ P Q b
    branchEquiv := fun j ↦ φ.graphIso.branchEquiv ((P.edges b).symm j).val.val
    legVertex_comm := by
      intro s
      apply Subtype.val_injective.comp (Q.vertices _).symm.injective
      change ((Q.vertices _).symm (vertices φ P Q b (P.vertices b (P.atMark b _)))).val =
        ((Q.vertices _).symm (Q.vertices _ (Q.atMark _ _))).val
      rw [vertices_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases s with
      | none => exact φ.graphIso.endpoint_comm e b
      | some s => exact φ.graphIso.legVertex_comm s.val
    endpoint_comm := by
      intro j i
      apply Subtype.val_injective.comp (Q.vertices _).symm.injective
      change ((Q.vertices _).symm (vertices φ P Q b (P.vertices b (P.atEdge b _ i)))).val =
        ((Q.vertices _).symm (Q.vertices _ (Q.atEdge _ _ _))).val
      rw [vertices_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      change φ.graphIso.vertexEquiv (G.graph.endpoint ((P.edges b).symm j).val.val i) =
        H.graph.endpoint ((Q.edges _).symm (edges φ P Q b j)).val.val _
      rw [edges_apply]
      exact φ.graphIso.endpoint_comm _ i
    genus_comm := by
      intro v
      change H.graph.genus ((Q.vertices _).symm (vertices φ P Q b v)).val = _
      rw [vertices_apply]
      exact φ.graphIso.genus_comm _ }
  kappaPower_comm := by
    intro v i
    change H.kappaPower ((Q.vertices _).symm (vertices φ P Q b v)).val i = _
    rw [vertices_apply]
    exact φ.kappaPower_comm _ _
  legPsiPower_comm := by
    rintro (_ | s)
    · exact φ.halfEdgePsiPower_comm e b
    · exact φ.legPsiPower_comm s.val
  halfEdgePsiPower_comm := by
    intro j i
    change H.halfEdgePsiPower ((Q.edges _).symm (edges φ P Q b j)).val.val _ = _
    rw [edges_apply]
    exact φ.halfEdgePsiPower_comm _ _

end AxiomaticGW.GKM.GiventalBridgeTransport

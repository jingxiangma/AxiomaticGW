/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleCutInjective
public import AxiomaticGW.GKM.GiventalHandleTransverse

/-! # Cutting a reglued marked stratum returns its normalization

The numbered branches retain the order of the two original markings,
including their cotangent degrees. Only the enumeration of old edges changes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleCutInjective
open GiventalRefinementHandleRealization GiventalRefinementOrbits GiventalHandleTransverse
variable {S : Type} [Fintype S] {g : ℕ}

private def oldEdges (n : ℕ) : Fin n ≃ {j : Fin (n + 1) // j ≠ Fin.last n} :=
  Equiv.ofBijective (fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩) (by
    constructor
    · intro j k eq
      exact Fin.ext (congrArg (fun x ↦ x.val.val) eq)
    · rintro ⟨j,h⟩
      cases j using Fin.lastCases with
      | last => exact (h rfl).elim
      | cast k => exact ⟨k,rfl⟩)

/-- Gluing two ordered labels and immediately cutting their new edge preserves
the complete labelled decorated normalization stratum. -/
theorem cut_reglue (x : TautologicalStratum g (Option (Option S))) :
    cutStratum g (reglueClass x) = some x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    obtain ⟨D,hg⟩ := P
    let t := newFlag D
    let hc := StableGraphCode.connectedAway_glued D.graph
    let C := orderedCut (G := D.nonseparating) t hc
    have hgen : D.nonseparating.graph.totalGenus = g + 1 := by
      rw [show D.nonseparating.graph.totalGenus = _ from D.graph.nonseparating_totalGenus, hg]
    change cutStratum g (Quotient.mk _ ⟨D.nonseparating,t⟩) = _
    rw [cutStratum_mk g D.nonseparating t hgen hc]
    apply congrArg some
    apply TautologicalStratum.mk_eq_mk
    let edges : Fin C.graph.edgeCount ≃ Fin D.graph.edgeCount :=
      (Fintype.equivFin _).symm.trans (oldEdges D.graph.edgeCount).symm
    have old (j : Fin C.graph.edgeCount) :
        StableGraphCode.cutEdgeNumbering t.1 j.castSucc = (edges j).castSucc :=
      (StableGraphCode.cutEdgeNumbering_old t.1 j).trans
        (congrArg Subtype.val ((oldEdges D.graph.edgeCount).apply_symm_apply _)).symm
    refine ⟨{
      graphIso := {
        vertexEquiv := Equiv.refl _
        edgeEquiv := edges
        branchEquiv := fun _ ↦ Equiv.refl _
        legVertex_comm := ?_
        endpoint_comm := ?_
        genus_comm := fun _ ↦ rfl }
      kappaPower_comm := fun _ _ ↦ rfl
      legPsiPower_comm := ?_
      halfEdgePsiPower_comm := ?_ }⟩
    · intro s
      obtain ⟨first,second,oldLeg⟩ := cut_markings (G := D.nonseparating) t hc
      rcases s with _ | (_ | s)
      · exact first.trans D.graph.nonseparating_endpoint_last_zero
      · exact second.trans D.graph.nonseparating_endpoint_last_one
      · exact oldLeg s
    · intro j b
      change D.graph.nonseparating.endpoint (StableGraphCode.cutEdgeNumbering t.1 j.castSucc) b = _
      exact (congrArg (fun i ↦ D.graph.nonseparating.endpoint i b) (old j)).trans
        (D.graph.nonseparating_endpoint_castSucc (edges j) b)
    · intro s
      rw [orderedCut_legPsi]
      rcases s with _ | (_ | s)
      · exact D.nonseparating_halfEdgePsi_last_zero.symm
      · exact D.nonseparating_halfEdgePsi_last_one.symm
      · rfl
    · intro j b
      exact ((congrArg (fun i ↦ D.nonseparating.halfEdgePsiPower i b) (old j)).trans
        (D.nonseparating_halfEdgePsi_castSucc (edges j) b)).symm

end AxiomaticGW.GKM.GiventalHandleCutInjective

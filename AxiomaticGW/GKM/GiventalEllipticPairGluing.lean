/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticPair
import AxiomaticGW.GKM.GiventalBridgeGluing

/-! # Recovery of the marked and unmarked elliptic inputs

The distinguished edge of a separating gluing is oriented by the old marking.
Cutting there recovers the two input strata in their original order, even after
identifying the external label set with the standard singleton.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticPairGluing

open GiventalEllipticPair (pair component)
open TautologicalStratum (mk mk_eq_mk)

section
variable {S : Type} [Fintype S] (G : DecoratedStableGraph S) (a : S ≃ Fin 1)
    {e : Fin G.graph.edgeCount} (P : (G.relabel a).graph.BridgePartition e)

/-- The endpoints and surviving paths are independent of external labels. -/
private def original : G.graph.BridgePartition e :=
  ⟨P.side, P.cut_side, P.edge_side, P.same⟩

/-- The vertex and edge fibers are unchanged under external relabeling.
There is only one possible old label, so the two numberings agree there. -/
private theorem component_relabel (hg : (G.relabel a).graph.totalGenus = 2)
    (b c : Fin 2) (h : b = c) {n : ℕ} (m : P.Mark b ≃ Fin n)
    (k : (original G a P).Mark c ≃ Fin n)
    (A : DecoratedStableGraph (Option (Fin n))) (hA : A.graph.totalGenus = 1)
    (φ : A.Iso ((G.cutSeparating (original G a P) c).relabel k.optionCongr)) :
    component (G.relabel a) hg P b m = mk A hA := by
  subst c
  have labels (s : Fin n) : (k.symm s).val = a.symm (m.symm s).val :=
    a.injective (Subsingleton.elim _ _)
  let ψ : ((G.cutSeparating (original G a P) b).relabel k.optionCongr).Iso
      (((G.relabel a).cutSeparating P b).relabel m.optionCongr) := {
    graphIso := {
      vertexEquiv := Equiv.refl _
      edgeEquiv := Equiv.refl _
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := by
        rintro (_ | s)
        · rfl
        · exact congrArg (P.vertices b) (Subtype.ext (congrArg G.graph.legVertex (labels s)))
      endpoint_comm := fun _ _ ↦ rfl
      genus_comm := fun _ ↦ rfl }
    kappaPower_comm := fun _ _ ↦ rfl
    legPsiPower_comm := by
      rintro (_ | s)
      · rfl
      · exact congrArg G.legPsiPower (labels s).symm
    halfEdgePsiPower_comm := fun _ _ ↦ rfl }
  exact mk_eq_mk _ _ ⟨(φ.trans ψ).symm⟩

end

variable (L : DecoratedStableGraph (Option (Fin 1))) (R : DecoratedStableGraph (Option (Fin 0)))
    (a : Fin 1 ⊕ Fin 0 ≃ Fin 1)

/-- Renumbering the unique remaining leg preserves the new bridge. -/
theorem separating : ¬ ((L.separating R).relabel a).graph.ConnectedAway (Fin.last _) :=
  GiventalBridgeGluing.separating L R

/-- Recutting the bridge recovers the input strata in marked-first order. -/
theorem recover (hl : L.graph.totalGenus = 1) (hr : R.graph.totalGenus = 1)
    (hg : ((L.separating R).relabel a).graph.totalGenus = 2)
    (he : ¬ ((L.separating R).relabel a).graph.ConnectedAway (Fin.last _)) :
    pair ((L.separating R).relabel a) hg (Fin.last _) he = (mk L hl, mk R hr) := by
  let H := (L.separating R).relabel a
  let P := H.graph.bridgePartition (Fin.last _) he
  let Q := original (L.separating R) a P
  have mark : a.symm 0 = Sum.inl 0 := a.injective (Subsingleton.elim _ _)
  have hb : P.side (H.graph.legVertex 0) = 0 := by
    change Q.side ((L.separating R).graph.legVertex (a.symm 0)) = 0
    rw [mark]
    exact GiventalBridgeGluing.side_left L R Q (L.graph.legVertex (some 0))
  have hc : Equiv.swap 0 1 (P.side (H.graph.legVertex 0)) = 1 := by
    rw [hb, Equiv.swap_apply_left]
  exact Prod.ext
    (component_relabel (L.separating R) a P hg _ 0 hb _
      (GiventalBridgeGluing.leftLabels L R Q) L hl (GiventalBridgeGluing.leftIso L R Q))
    (component_relabel (L.separating R) a P hg _ 1 hc _
      (GiventalBridgeGluing.rightLabels L R Q) R hr (GiventalBridgeGluing.rightIso L R Q))

end AxiomaticGW.GKM.GiventalEllipticPairGluing

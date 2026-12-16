/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNode
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.Tautological.SeparatingCut

/-! # Givental graph coefficient at an arbitrary separating edge

The terms are indexed by the original vertex colours. All factors other than
the chosen edge are grouped on its two normalizations. The original decorated
graph supplies the automorphism denominator and both ordered half-edge powers. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphNode
open GiventalGraphAction

variable {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    {S : Type} [Fintype S] {N : ℕ}

/-- Factor the coefficient on the original imported graph using the two actual components
of its complement at the selected edge. External insertions keep their original labels. -/
theorem separating_at (J : Factors N A ι W) (G : DecoratedStableGraph S)
    (e : Fin G.graph.edgeCount) (h : ¬ G.graph.ConnectedAway e) (hd : G.codimension ≤ N)
    (a : S → W) :
    let P := G.graph.bridgePartition e h
    J.coefficient G a = algebraMap ℚ A (G.automorphismCount : ℚ)⁻¹ *
      ∑ c : Fin G.graph.vertexCount → ι,
        retained J (G.cutSeparating P 0) some (fun v ↦ c ((P.vertices 0).symm v).val)
          (fun s ↦ a s.val) *
        retained J (G.cutSeparating P 1) some (fun v ↦ c ((P.vertices 1).symm v).val)
          (fun t ↦ a t.val) *
        J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
          (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1)) := by
  intro P
  let L := G.cutSeparating P 0
  let H := G.cutSeparating P 1
  have ha : (a ∘ P.labels) = Sum.elim (fun s : P.Mark 0 ↦ a s.val) (fun t : P.Mark 1 ↦ a t.val) :=
    funext fun x ↦ by cases x <;> rfl
  have hc := J.coefficient_iso (G.normalizeSeparatingIso e h).symm hd a
  change J.coefficient G a = J.coefficient ((L.separating H).relabel P.labels) a at hc
  rw [J.coefficient_relabel, ha] at hc
  have aut := (G.reglueSeparatingCut P).automorphismCount_eq
  rw [DecoratedStableGraph.relabel_automorphismCount] at aut
  rw [hc, separating_coefficient]
  change algebraMap ℚ A ((L.separating H).automorphismCount : ℚ)⁻¹ * _ = _
  rw [show (L.separating H).automorphismCount = G.automorphismCount from aut]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr P.vertexNumbering.symm (Equiv.refl ι))
  intro c
  let d := fun v ↦ c (P.vertexNumbering v)
  have left (v : Fin L.graph.vertexCount) :
      d (finSumFinEquiv (.inl v)) = c ((P.vertices 0).symm v).val := congrArg c (P.vertex_left v)
  have right (v : Fin H.graph.vertexCount) :
      d (finSumFinEquiv (.inr v)) = c ((P.vertices 1).symm v).val := congrArg c (P.vertex_right v)
  have x : d (finSumFinEquiv (.inl (L.graph.legVertex none))) = c (G.graph.endpoint e 0) :=
    (left _).trans (congrArg (fun v : P.Vertex 0 ↦ c v.val)
      ((P.vertices 0).symm_apply_apply (P.atMark 0 none)))
  have y : d (finSumFinEquiv (.inr (H.graph.legVertex none))) = c (G.graph.endpoint e 1) :=
    (right _).trans (congrArg (fun v : P.Vertex 1 ↦ c v.val)
      ((P.vertices 1).symm_apply_apply (P.atMark 1 none)))
  change _ = retained J L some (fun v ↦ d (finSumFinEquiv (.inl v))) _ *
    retained J H some (fun v ↦ d (finSumFinEquiv (.inr v))) _ *
    J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (d (finSumFinEquiv (.inl (L.graph.legVertex none))))
      (d (finSumFinEquiv (.inr (H.graph.legVertex none))))
  rw [x, y, funext left, funext right]

end AxiomaticGW.GKM.GiventalGraphNode

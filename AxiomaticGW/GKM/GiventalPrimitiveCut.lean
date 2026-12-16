/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNode
public import AxiomaticGW.GKM.GiventalPrimitiveColor

/-! # Retained factors at a distinguished bridge

Split the three products before inserting the moving edge. This keeps the
original order of the two flags on every surviving edge and works even if
the missing factor vanishes. The original graph supplies its own symmetry
divisor separately.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveCut

open GiventalGraphAction (Factors)
open GiventalGraphNode (retained)
open GiventalPrimitiveColor (pair)
open StableGraphCode.BridgePartition (sideEquiv)

variable {K ι W : Type*} [CommRing K] {N : ℕ} {S : Type} [Fintype S]

private theorem prod_sides {A : Type} [Fintype A] (side : A → Fin 2) (f : A → K) :
    ∏ x, f x = (∏ x : {x // side x = 0}, f x.val) * ∏ x : {x // side x = 1}, f x.val := by
  rw [← Fintype.prod_equiv (sideEquiv side) (fun x ↦ f (sideEquiv side x)) f (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  rfl

/-- Without its bridge factor, the ordered two-color weight is exactly the product
of the retained weights of the two normalized components. Each original insertion
is used on its own side and neither new marking gets an external leg. -/
theorem separating (J : Factors N K ι W) (G : DecoratedStableGraph S)
    (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) (i j : ι) (a : S → W) :
    let P := G.graph.bridgePartition e he
    let c := pair G.graph e he i j
    (∏ v, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
      (∏ s, J.leg (G.legPsiPower s) (c (G.graph.legVertex s)) (a s)) *
      (∏ k ∈ Finset.univ.erase e, J.edge (G.halfEdgePsiPower k 0) (G.halfEdgePsiPower k 1)
        (c (G.graph.endpoint k 0)) (c (G.graph.endpoint k 1))) =
      retained J (G.cutSeparating P 0) some (fun _ ↦ i) (fun s ↦ a s.val) *
      retained J (G.cutSeparating P 1) some (fun _ ↦ j) (fun s ↦ a s.val) := by
  intro P c
  let vertex := fun v ↦ J.vertex (c v) (G.graph.genus v) (G.kappaPower v)
  let leg := fun s ↦ J.leg (G.legPsiPower s) (c (G.graph.legVertex s)) (a s)
  let edge := fun k ↦ J.edge (G.halfEdgePsiPower k 0) (G.halfEdgePsiPower k 1)
    (c (G.graph.endpoint k 0)) (c (G.graph.endpoint k 1))
  have component (b : Fin 2) :
      retained J (G.cutSeparating P b) some (fun _ ↦ ![i, j] b) (fun s ↦ a s.val) =
        (∏ v : P.Vertex b, vertex v.val) * (∏ s : P.Mark b, leg s.val) *
        ∏ k : P.Edge b, edge k.val.val := by
    have color (v) (hv : P.side v = b) : c v = ![i, j] b := congrArg ![i, j] hv
    rw [retained]
    congr 1
    · congr 1
      · apply Fintype.prod_equiv (P.vertices b).symm
        intro v
        dsimp only [vertex]
        rw [color _ ((P.vertices b).symm v).property]
        rfl
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        dsimp only [leg]
        rw [color _ s.property]
        rfl
    · apply Fintype.prod_equiv (P.edges b).symm
      intro k
      let q := (P.edges b).symm k
      dsimp only [edge]
      rw [color _ q.property, color _ ((P.edge_side _ q.val.property 1).trans q.property)]
      rfl
  have old := Finset.prod_subtype (Finset.univ.erase e)
    (p := fun k ↦ k ≠ e) (F := inferInstance)
    (fun k ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) edge
  change (∏ v, vertex v) * (∏ s, leg s) * (∏ k ∈ Finset.univ.erase e, edge k) = _
  rw [old, prod_sides P.side vertex, prod_sides (fun s ↦ P.side (G.graph.legVertex s)) leg,
    prod_sides (fun k : {k // k ≠ e} ↦ P.side (G.graph.endpoint k.val 0))
      (fun k ↦ edge k.val)]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (component 0).symm (component 1).symm)
  rw [mul_mul_mul_comm (∏ v : P.Vertex 0, vertex v.val), mul_mul_mul_comm]

end AxiomaticGW.GKM.GiventalPrimitiveCut

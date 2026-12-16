/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementHandleRealization
public import AxiomaticGW.GKM.GiventalEllipticSelfPullback

/-! # Transverse refinements of two irreducible boundaries

In a common refinement with disjoint distinguished edges, contracting either edge
gives a one-vertex graph. Thus both edges are loops at one vertex or both join
the same two vertices. Ordering the cut distinguishes the two components of
the parallel case, including at empty arity or when a positive-genus vertex
has no old markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleTransverse
open GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType GiventalNodeOrbits
open GiventalRefinementHandleRealization
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} {B : OrderedBoundary S}

private theorem vertex_eq {n : ℕ} (hn : n = 1) (v w : Fin n) : v = w := by
  subst n
  exact Subsingleton.elim _ _

/-- In the parallel case the two branches of *each* edge enumerate the vertices.
In the loop case both branches of every edge land on the unique vertex. -/
def Shape (Γ : StableGraphCode S) : Prop :=
  Γ.edgeCount = 2 ∧ (Γ.vertexCount = 1 ∨
    Γ.vertexCount = 2 ∧ ∀ j, Function.Bijective (Γ.endpoint j))

private theorem ends_surjective (m : Maps G H) (f : VertexMap m)
    (hv : H.graph.vertexCount = 1) :
    Function.Surjective (G.graph.endpoint m.boundary.1) := by
  intro v
  have path := (f.same (G.graph.endpoint m.boundary.1 0) v).mpr (vertex_eq hv _ _)
  rcases (fiber_iff m _ _).mp path with eq | ⟨_, _, h | h⟩
  · exact ⟨0, eq⟩
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- Cutting the ordered handle leaves a connected graph. -/
theorem connectedAway (m : Maps G H) (k : B.Contraction m.boundary)
    (hv : B.graph.vertexCount = 1) : G.graph.ConnectedAway m.boundary.1 :=
  fun v w ↦ (k.same v w).mpr (vertex_eq hv _ _)

/-- If one retained input edge survives the cut of an irreducible boundary, each
normalization vertex is incident to that edge (also allowing a one-vertex graph). -/
theorem input_endpoint_surjective (m : Maps G H) (k : B.Contraction m.boundary)
    (hv : B.graph.vertexCount = 1) (i : Fin H.graph.edgeCount)
    (only : ∀ j, j = i) : Function.Surjective (G.graph.endpoint (m.inputEdges i)) := by
  intro v
  cases connectedAway m k hv (G.graph.endpoint (m.inputEdges i) 0) v with
  | refl => exact ⟨0,rfl⟩
  | tail _ adj =>
    obtain ⟨⟨j, hj⟩, ends⟩ := adj
    obtain ⟨e, rfl⟩ := (m.jointCover j).resolve_left hj
    obtain rfl := only e
    rcases ends with h | h
    · exact ⟨1,h.2⟩
    · exact ⟨0,h.2⟩

/-- The complete list of possible underlying topologies at arbitrary genus and arity. -/
theorem shape (m : Maps G H) (f : VertexMap m) (k : B.Contraction m.boundary)
    (hH : H.graph.vertexCount = 1) (hB : B.graph.vertexCount = 1)
    (he : H.graph.edgeCount = 1) (ht : m.boundary.1 ∉ Set.range m.inputEdges) :
    Shape G.graph := by
  classical
  refine ⟨by rw [m.edgeCount, if_neg ht, he], ?_⟩
  have first := ends_surjective m f hH
  have le := Fintype.card_le_of_surjective _ first
  simp only [Fintype.card_fin] at le
  by_cases one : G.graph.vertexCount = 1
  · exact Or.inl one
  have two : G.graph.vertexCount = 2 := by have := G.graph.vertexCount_pos; omega
  refine Or.inr ⟨two, fun j ↦ ?_⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨?_, by simp only [Fintype.card_fin, two]⟩
  rcases m.jointCover j with rfl | ⟨i,rfl⟩
  · exact first
  · exact input_endpoint_surjective m k hB i (fun j ↦ vertex_eq he j i)

/-- The ordered first branch specifies a distinguished side of a parallel pair. -/
def firstSide (t : Flag G) (v : Vertex G) : Bool := decide (v = atFlag G t)

theorem cut_markings (t : Flag G) (hc : G.graph.ConnectedAway t.1) :
    (orderedCut t hc).graph.legVertex none = atFlag G t ∧
    (orderedCut t hc).graph.legVertex (some none) = atFlag G (mate t) ∧
    ∀ s, (orderedCut t hc).graph.legVertex (some (some s)) = G.graph.legVertex s := by
  obtain ⟨j,b⟩ := t
  fin_cases b <;> exact ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The cut has a single surviving edge, with its original endpoint assignment. -/
theorem cut_edge (t : Flag G) (hc : G.graph.ConnectedAway t.1) (he : G.graph.edgeCount = 2) :
    (orderedCut t hc).graph.edgeCount = 1 ∧
    ∀ j, ∃ i : Fin G.graph.edgeCount, i ≠ t.1 ∧
      (orderedCut t hc).graph.endpoint j = G.graph.endpoint i := by
  constructor
  · change Fintype.card {j : Fin G.graph.edgeCount // j ≠ t.1} = 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq, he]
  · intro j
    refine ⟨((Fintype.equivFin {i // i ≠ t.1}).symm j).val,
      ((Fintype.equivFin {i // i ≠ t.1}).symm j).property, ?_⟩
    change G.graph.endpoint (StableGraphCode.cutEdgeNumbering t.1 j.castSucc) = _
    exact congrArg G.graph.endpoint (StableGraphCode.cutEdgeNumbering_old t.1 j)

/-- In the two-vertex case cutting the handle leaves a separating edge. Its ordered
node markings lie on opposite components. -/
theorem cut_parallel (t : Flag G) (hc : G.graph.ConnectedAway t.1)
    (he : G.graph.edgeCount = 2) (par : ∀ j, Function.Bijective (G.graph.endpoint j)) :
    (orderedCut t hc).graph.edgeCount = 1 ∧
      (∀ j, Function.Bijective ((orderedCut t hc).graph.endpoint j)) ∧
      (orderedCut t hc).graph.legVertex none ≠ (orderedCut t hc).graph.legVertex (some none) := by
  obtain ⟨edges, survives⟩ := cut_edge t hc he
  obtain ⟨first, second, _⟩ := cut_markings t hc
  refine ⟨edges, fun j ↦ ?_, ?_⟩
  · obtain ⟨i, _, h⟩ := survives j
    rw [h]
    exact par i
  · rw [first, second]
    apply (par t.1).injective.ne
    exact (show ∀ i : Fin 2, i ≠ Equiv.swap 0 1 i by decide +kernel) t.2

private theorem internal_flags (v : Vertex G)
    (par : ∀ j, Function.Bijective (G.graph.endpoint j)) :
    Fintype.card {p : Flag G // atFlag G p = v} = G.graph.edgeCount := by
  let forget (p : {p : Flag G // atFlag G p = v}) := p.val.1
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ heq
      change i = j at heq
      subst j
      exact Subtype.ext (Prod.ext rfl ((par i).injective (ha.trans hb.symm)))
    · intro i
      obtain ⟨a,ha⟩ := (par i).surjective v
      exact ⟨⟨(i,a),ha⟩,rfl⟩
  simpa only [Fintype.card_fin] using Fintype.card_of_bijective bij

/-- A rational component of a parallel pair carries an old marking by stability. -/
theorem marked_of_genus_zero (v : Vertex G) (hg : G.graph.genus v = 0)
    (he : G.graph.edgeCount = 2) (par : ∀ j, Function.Bijective (G.graph.endpoint j)) :
    ∃ s, G.graph.legVertex s = v := by
  have st := G.graph.stable v
  have flags := internal_flags v par
  change 3 ≤ 2 * G.graph.genus v + Fintype.card {s : S // G.graph.legVertex s = v} +
    Fintype.card {p : Flag G // atFlag G p = v} at st
  have pos : 0 < Fintype.card {s : S // G.graph.legVertex s = v} := by omega
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨s.val,s.property⟩

/-- At genus one the two-loop case is impossible. All vertices of a transverse
refinement are rational and each of its two components carries an old marking. -/
theorem elliptic (sh : Shape G.graph) (hg : G.graph.totalGenus = 1) :
    (∀ j, Function.Bijective (G.graph.endpoint j)) ∧
      (∀ v, G.graph.genus v = 0) ∧ Function.Surjective G.graph.legVertex := by
  obtain ⟨he, one | ⟨two, par⟩⟩ := sh
  · simp only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, he, one] at hg
    omega
  · simp only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, he, two] at hg
    have zero (v : Vertex G) : G.graph.genus v = 0 := by
      have h := Finset.single_le_sum (f := G.graph.genus)
        (fun i (_ : i ∈ Finset.univ) ↦ Nat.zero_le _) (Finset.mem_univ v)
      omega
    exact ⟨par, zero, fun v ↦ marked_of_genus_zero v (zero v) he par⟩

/-- The labelled partition of each genus-one transverse refinement occurs exactly
once in the geometric elliptic self-pullback formula, with the first node fixed. -/
theorem elliptic_partition (t : Flag G) (sh : Shape G.graph) (hg : G.graph.totalGenus = 1)
    (n : ℕ) (e : GiventalEllipticSelfPullback.Old n ≃ S) :
    ∃! i : GiventalEllipticSelfPullback.Index n, ∀ s,
      (let d := GiventalEllipticSelfPullback.labelled n e i
       d.side (some (some s)) == d.side none) = firstSide t (G.graph.legVertex s) := by
  obtain ⟨par, _, marks⟩ := elliptic sh hg
  apply GiventalEllipticSelfPullback.labelled_partition_unique
  intro b
  cases b
  · obtain ⟨s,hs⟩ := marks (atFlag G (mate t))
    refine ⟨s, ?_⟩
    change decide (G.graph.legVertex s = atFlag G t) = false
    rw [hs]
    apply decide_eq_false
    apply (par t.1).injective.ne
    exact (show ∀ i : Fin 2, Equiv.swap 0 1 i ≠ i by decide +kernel) t.2
  · obtain ⟨s,hs⟩ := marks (atFlag G t)
    refine ⟨s, ?_⟩
    change decide (G.graph.legVertex s = atFlag G t) = true
    rw [hs]
    exact decide_eq_true rfl

end AxiomaticGW.GKM.GiventalHandleTransverse

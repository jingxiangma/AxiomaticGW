/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementSupport

/-! # Incidences in the boundary pullback of a decorated smooth vertex

A contraction from a one-edge refinement to an ordered boundary is a labelled graph
isomorphism. Consequently the arbitrary-genus smooth-vertex expansion has a single
underlying ordered incidence, even when positive kappa powers split across vertices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCorollaRefinement
open GiventalBoundaryContraction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryType
open GiventalRefinementTerms GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalRefinementSupport
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}
  {B : OrderedBoundary S} {t : Flag G}

private theorem away_eq (one : ∀ j, j = t.1) {v w : Vertex G}
    (p : G.graph.AwayPath t.1 v w) : v = w := by
  cases p with
  | refl => rfl
  | tail _ adj => obtain ⟨j, _⟩ := adj; exact (j.property (one j.val)).elim

theorem vertex_injective (b : B.Contraction t) (one : ∀ j, j = t.1) :
    Function.Injective b.vertex :=
  fun _ _ h ↦ away_eq one ((b.same _ _).2 h)

theorem vertex_genus (b : B.Contraction t) (one : ∀ j, j = t.1) (v : Vertex G) :
    B.graph.genus (b.vertex v) = G.graph.genus v := by
  classical
  have hv : Finset.univ.filter (fun x ↦ b.vertex x = b.vertex v) = {v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (vertex_injective b one).eq_iff
  have he : Finset.univ.filter
      (fun j ↦ j ≠ t.1 ∧ b.vertex (G.graph.endpoint j 0) = b.vertex v) = ∅ := by
    apply Finset.filter_false_of_mem
    exact fun j _ h ↦ h.1 (one j)
  rw [← b.genera, OrderedBoundary.genusOver, hv, he]
  simp only [Finset.sum_singleton, Finset.card_empty, Finset.card_singleton, Nat.add_sub_cancel,
    Nat.add_zero]

/-- If the marked edge is the only edge, the boundary contraction induces the unique
incidence isomorphism that sends its distinguished flag to the boundary's first flag. -/
def orderedIso (b : B.Contraction t) (one : ∀ j, j = t.1) : G.graph.Iso B.graph where
  vertexEquiv := Equiv.ofBijective b.vertex ⟨vertex_injective b one, b.onto⟩
  edgeEquiv := {
    toFun := fun _ ↦ B.edge, invFun := fun _ ↦ t.1
    left_inv := fun j ↦ (one j).symm, right_inv := fun j ↦ (B.only j).symm }
  branchEquiv := fun _ ↦ Equiv.swap t.2 B.first
  legVertex_comm := b.markings
  endpoint_comm := by
    intro j i
    change b.vertex (G.graph.endpoint j i) = B.graph.endpoint B.edge (Equiv.swap t.2 B.first i)
    rw [one j]
    by_cases h : i = t.2
    · rw [h, Equiv.swap_apply_left]
      exact b.first
    · have flip : ∀ i k l : Fin 2, i ≠ k →
          i = Equiv.swap 0 1 k ∧ Equiv.swap k l i = Equiv.swap 0 1 l := by decide +kernel
      obtain ⟨hi, hr⟩ := flip i t.2 B.first h
      rw [hr, hi]
      exact b.second
  genus_comm := vertex_genus b one

/-- Erase the decoration but retain the edge and its distinguished first flag. -/
def incidence (q : MarkedClass S) : MarkedClass S :=
  Quotient.liftOn q (fun z ↦ Quotient.mk _ ⟨bare z.graph.graph, z.boundary⟩)
    fun _ _ ⟨e, h⟩ ↦ Quotient.sound ⟨bareIso e.graphIso, h⟩

/-- The undecorated ordered boundary itself as a marked isomorphism class. -/
def boundaryClass (B : OrderedBoundary S) : MarkedClass S :=
  Quotient.mk _ ⟨bare B.graph, B.edge, B.first⟩

/-- No other unlabelled or differently oriented incidence can occur in the
boundary restriction of an edgeless input, regardless of its decorations. -/
theorem edgeless_support (H : DecoratedStableGraph S) (hH : H.graph.edgeCount = 0)
    (B : OrderedBoundary S) (q : MarkedClass S) (hq : q ∈ (expansion H B).support) :
    incidence q = boundaryClass B := by
  obtain ⟨y, _, ⟨w⟩⟩ := expansion_witness H B q hq
  have one : ∀ j, j = w.maps.boundary.1 := by
    intro j
    rcases w.maps.cover j with e | ⟨u, _⟩
    · exact e
    · exact (by have h := u.1.isLt; omega : False).elim
  rw [w.output]
  apply Quotient.sound
  refine ⟨bareIso (orderedIso (G := bare y.out.1.graph) w.boundary one), Prod.ext rfl ?_⟩
  exact Equiv.swap_apply_left _ _

end AxiomaticGW.GKM.GiventalCorollaRefinement

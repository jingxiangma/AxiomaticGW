/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleRationalTail

/-! # Uniqueness of the ordered rational-tail common refinement

The projections to the separating input identify the two vertex sets.
The ordered handle flag and both flags of the retained bridge determine
the edge identifications, even when old markings occur on just one side.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleRationalTail
open GiventalBoundaryContraction GiventalBoundaryLifts GiventalNodeOrbits GiventalBoundaryType
open GiventalRefinementEnumeration GiventalRefinementOrbits GiventalHandleTransverse
variable {S : Type} [Fintype S] {G L H : DecoratedStableGraph S} {B : OrderedBoundary S}

/-- A graph identification respecting both projections on all retained internal flags. -/
structure LiftIso (m : Maps G H) (n : Maps L H) where
  graphIso : G.graph.Iso L.graph
  boundary : flagIso (bareIso graphIso) m.boundary = n.boundary
  input : ∀ t, flagIso (bareIso graphIso) (m.input t) = n.input t

/-- Any two eligible lifts of the ordered handle and fixed separating input are
isomorphic as labelled graphs with both flag maps. Their input may be decorated. -/
def liftIso (m : Maps G H) (n : Maps L H) (fm : VertexMap m) (fn : VertexMap n)
    (pm : Profile m fm) (pn : Profile n fn) (he : H.graph.edgeCount = 1)
    (hm : ∀ s, fm.toFun (G.graph.legVertex s) = H.graph.legVertex s)
    (hn : ∀ s, fn.toFun (L.graph.legVertex s) = H.graph.legVertex s) : LiftIso m n := by
  classical
  let v := (Equiv.ofBijective fm.toFun pm.bijective).trans
    (Equiv.ofBijective fn.toFun pn.bijective).symm
  have projects (x : Vertex G) : fn.toFun (v x) = fm.toFun x :=
    (Equiv.ofBijective fn.toFun pn.bijective).apply_symm_apply _
  have core : v (atFlag G m.boundary) = atFlag L n.boundary := by
    have a := pm.genus (atFlag G m.boundary)
    have b := pn.genus (v (atFlag G m.boundary))
    rw [projects, a, if_pos rfl] at b
    by_contra h
    rw [if_neg h] at b
    contradiction
  let initial := finCongr (pm.edges.trans pn.edges.symm)
  let edges := initial.trans (Equiv.swap (initial m.boundary.1) n.boundary.1)
  have eb : edges m.boundary.1 = n.boundary.1 := Equiv.swap_apply_left _ _
  have hmt := transverse_of_two m pm.edges he
  have singleton (i j : Fin H.graph.edgeCount) : i = j := by
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  have er (i : Fin H.graph.edgeCount) : edges (m.inputEdges i) = n.inputEdges i := by
    rcases n.jointCover (edges (m.inputEdges i)) with h | ⟨j,h⟩
    · exact (hmt ⟨i,edges.injective (h.trans eb.symm)⟩).elim
    · exact h.symm.trans (congrArg n.inputEdges (singleton j i))
  let i := singleEdge he
  let branch (j : Fin G.graph.edgeCount) := if j = m.boundary.1 then
    Equiv.swap m.boundary.2 n.boundary.2 else (inputBranches m i).symm.trans (inputBranches n i)
  have ib (t : Flag H) : branch (m.input t).1 (m.input t).2 = (n.input t).2 := by
    obtain ⟨j,b⟩ := t
    obtain rfl := singleton j i
    have ne : (m.input (i,b)).1 ≠ m.boundary.1 :=
      fun h ↦ hmt ⟨i,(m.input_edge (i,b)).symm.trans h⟩
    simp only [branch, if_neg ne, Equiv.trans_apply]
    change inputBranches n i ((inputBranches m i).symm (inputBranches m i b)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have ie (t : Flag H) : edges (m.input t).1 = (n.input t).1 := by
    rw [m.input_edge, n.input_edge, er]
  let φ : G.graph.Iso L.graph := {
    vertexEquiv := v
    edgeEquiv := edges
    branchEquiv := branch
    legVertex_comm := fun s ↦ pn.bijective.injective ((projects _).trans ((hm s).trans (hn s).symm))
    genus_comm := fun x ↦ (pn.rational _).trans (pm.rational x).symm
    endpoint_comm := fun j b ↦ by
      rcases m.jointCover j with rfl | ⟨d,rfl⟩
      · rw [eb, pm.loop, pn.loop, core]
      · have range : (m.inputEdges d,b) ∈ Set.range m.input :=
          (in_range_input m _).mpr ⟨d,rfl⟩
        obtain ⟨t,ht⟩ := range
        have same : v (atFlag G (m.input t)) = atFlag L (n.input t) :=
          pn.bijective.injective ((projects _).trans ((fm.incident t).trans (fn.incident t).symm))
        have endeq := congrArg₂ L.graph.endpoint (ie t) (ib t)
        rw [ht] at same endeq
        exact same.trans endeq.symm }
  refine ⟨φ,Prod.ext eb ?_,fun t ↦ Prod.ext (ie t) (ib t)⟩
  change (branch m.boundary.1) m.boundary.2 = _
  simp only [branch, if_pos rfl, Equiv.swap_apply_left]

end AxiomaticGW.GKM.GiventalHandleRationalTail

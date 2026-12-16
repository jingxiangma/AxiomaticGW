/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCoincidentSplit
public import AxiomaticGW.GKM.GiventalRefinementSupport

/-!
# The incidence of two strictly nested separating divisors

A marking on each of the main component, the intervening component and the inner tail
distinguishes all three vertices in any common refinement. The two ordered contractions
determine exactly which ends of the two edges meet at the intervening component.
The argument applies to decorated inputs and uses no genus restriction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} {B : OrderedBoundary S}

/-- The partition into main, middle and inner regions. Each has an old label.
The input separates the main from the other two regions, while the boundary
separates the inner region from the other two. -/
structure Nested (H : DecoratedStableGraph S) (B : OrderedBoundary S) where
  outer : Flag H
  only : ∀ j, j = outer.1
  split : atFlag H outer ≠ atFlag H (mate outer)
  cut : B.graph.endpoint B.edge B.first ≠ B.graph.endpoint B.edge (Equiv.swap 0 1 B.first)
  region : S → Fin 3
  onto : Function.Surjective region
  inputRegion : ∀ s, H.graph.legVertex s =
    if region s = 0 then atFlag H outer else atFlag H (mate outer)
  boundaryRegion : ∀ s, B.graph.legVertex s =
    if region s = 2 then B.graph.endpoint B.edge (Equiv.swap 0 1 B.first)
    else B.graph.endpoint B.edge B.first

namespace Nested
variable (d : Nested H B) (m : Maps G H) (f : VertexMap m)
  (hf : ∀ s, f.toFun (G.graph.legVertex s) = H.graph.legVertex s)
  (k : B.Contraction m.boundary)

/-- A representative marking in each of the three regions. -/
def label (i : Fin 3) : S := (d.onto i).choose

theorem inputLeg (i : Fin 3) : H.graph.legVertex (d.label i) =
    if i = 0 then atFlag H d.outer else atFlag H (mate d.outer) := by
  rw [d.inputRegion, show d.region (d.label i) = i from (d.onto i).choose_spec]

theorem boundaryLeg (i : Fin 3) : B.graph.legVertex (d.label i) =
    if i = 2 then B.graph.endpoint B.edge (Equiv.swap 0 1 B.first)
    else B.graph.endpoint B.edge B.first := by
  rw [d.boundaryRegion, show d.region (d.label i) = i from (d.onto i).choose_spec]

abbrev anchor (i : Fin 3) : Vertex G := G.graph.legVertex (d.label i)

include d hf k in
theorem anchor_injective : Function.Injective (d.anchor (G := G)) := by
  intro i j eq
  have hi := congrArg f.toFun eq
  have hb := congrArg k.vertex eq
  simp only [anchor, hf, d.inputLeg] at hi
  simp only [anchor, k.markings, d.boundaryLeg] at hb
  have hs := d.split
  have hc := d.cut
  fin_cases i <;> fin_cases j <;> simp_all

include d hf k in
theorem counts :
    m.boundary.1 ∉ Set.range m.inputEdges ∧ G.graph.edgeCount = 2 ∧ G.graph.vertexCount = 3 := by
  classical
  have lo := Fintype.card_le_of_injective _ (d.anchor_injective m f hf k)
  simp only [Fintype.card_fin] at lo
  have bound := G.graph.vertexCount_le_edgeCount_add_one
  have h := m.edgeCount
  have one : H.graph.edgeCount = 1 :=
    (GiventalCoincidentSplit.boundary H d.outer d.only).edgeCount
  split_ifs at h with e
  · omega
  · exact ⟨e, by omega, by omega⟩

/-- Number the refined vertices from outside to inside by their old labels. -/
def vertices : Fin 3 ≃ Vertex G :=
  Equiv.ofBijective d.anchor ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨d.anchor_injective m f hf k, by simp only [Fintype.card_fin, (d.counts m f hf k).2.2]⟩)

include d hf k in
/-- Knowing the two quotient vertices determines a refined vertex. In particular all
old markings, including those outside the three chosen labels, have forced incidence. -/
theorem projections_injective :
    Function.Injective (fun v : Vertex G ↦ (f.toFun v, k.vertex v)) := by
  intro v w h
  obtain ⟨i, rfl⟩ := (d.vertices m f hf k).surjective v
  obtain ⟨j, rfl⟩ := (d.vertices m f hf k).surjective w
  change (f.toFun (d.anchor i), k.vertex (d.anchor i)) =
    (f.toFun (d.anchor j), k.vertex (d.anchor j)) at h
  have hi := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  simp only [anchor, hf, d.inputLeg] at hi
  simp only [anchor, k.markings, d.boundaryLeg] at hb
  congr 1
  have hs := d.split
  have hc := d.cut
  fin_cases i <;> fin_cases j <;> simp_all

include d hf k in
/-- The retained edge runs from vertex zero to vertex one, and the cutting edge
runs from vertex one to vertex two. Thus the second input flag and the first
boundary flag meet at the same vertex. -/
theorem endpoints :
    atFlag G (m.input d.outer) = d.anchor 0 ∧
    atFlag G (m.input (mate d.outer)) = d.anchor 1 ∧
    atFlag G m.boundary = d.anchor 1 ∧ atFlag G (mate m.boundary) = d.anchor 2 := by
  have transv := (d.counts m f hf k).1
  have ret (t : Flag H) : (m.input t).1 ≠ m.boundary.1 := fun eq ↦
    transv ⟨t.1, (m.input_edge t).symm.trans eq⟩
  have along (z : Flag G) (hz : z.1 ≠ m.boundary.1) :
      k.vertex (atFlag G z) = k.vertex (atFlag G (mate z)) := by
    obtain ⟨j, b⟩ := z
    fin_cases b
    · exact (k.same _ _).mp (.single ⟨⟨j, hz⟩, Or.inl ⟨rfl, rfl⟩⟩)
    · exact (k.same _ _).mp (.single ⟨⟨j, hz⟩, Or.inr ⟨rfl, rfl⟩⟩)
  have overCut : f.toFun (atFlag G m.boundary) = f.toFun (atFlag G (mate m.boundary)) := by
    apply (f.same _ _).mp
    generalize ht : m.boundary = z at *
    obtain ⟨j, b⟩ := z
    fin_cases b
    · exact .single ⟨j, transv, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨j, transv, Or.inr ⟨rfl, rfl⟩⟩
  have a : atFlag G (m.input d.outer) = d.anchor 0 := by
    obtain ⟨i, eq⟩ := (d.vertices m f hf k).surjective (atFlag G (m.input d.outer))
    change d.anchor i = _ at eq
    have v := congrArg f.toFun eq
    simp only [anchor, hf, d.inputLeg, f.incident] at v
    have : i = 0 := by by_contra hn; rw [if_neg hn] at v; exact d.split v.symm
    exact eq.symm.trans (congrArg d.anchor this)
  have c : atFlag G (mate m.boundary) = d.anchor 2 := by
    obtain ⟨i, eq⟩ := (d.vertices m f hf k).surjective (atFlag G (mate m.boundary))
    change d.anchor i = _ at eq
    have v := congrArg k.vertex eq
    simp only [anchor, k.markings, d.boundaryLeg, k.second] at v
    have : i = 2 := by by_contra hn; rw [if_neg hn] at v; exact d.cut v
    exact eq.symm.trans (congrArg d.anchor this)
  refine ⟨a, d.projections_injective m f hf k (Prod.ext ?_ ?_),
    d.projections_injective m f hf k (Prod.ext ?_ ?_), c⟩
  · simp only [f.incident, anchor, hf, d.inputLeg, show (1 : Fin 3) ≠ 0 by decide, if_false]
  · change k.vertex (atFlag G (m.input (mate d.outer))) = k.vertex (d.anchor 1)
    rw [m.paired, ← along _ (ret _), a]
    simp only [anchor, k.markings, d.boundaryLeg, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, if_false]
  · change f.toFun (atFlag G m.boundary) = f.toFun (d.anchor 1)
    rw [overCut, c]
    simp only [anchor, hf, d.inputLeg, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 0 by decide, if_false]
  · change k.vertex (atFlag G m.boundary) = k.vertex (d.anchor 1)
    simp only [k.first, anchor, k.markings, d.boundaryLeg, show (1 : Fin 3) ≠ 2 by decide, if_false]

include hf k in
/-- The two contractions place every old leg on its prescribed vertex. -/
theorem legVertex (s : S) : G.graph.legVertex s = d.anchor (d.region s) := by
  apply d.projections_injective m f hf k
  exact Prod.ext ((hf s).trans ((d.inputRegion s).trans
    ((d.inputLeg _).symm.trans (hf _).symm)))
    ((k.markings s).trans ((d.boundaryRegion s).trans
    ((d.boundaryLeg _).symm.trans (k.markings _).symm)))

include d in
/-- The input and boundary one-edge labelled graphs cannot be isomorphic. -/
theorem not_iso (a : H.graph.Iso B.graph) : False := by
  have e : H.graph.legVertex (d.label 1) = H.graph.legVertex (d.label 2) := by
    simp only [d.inputLeg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, if_false]
  have h := congrArg a.vertexEquiv e
  simp only [a.legVertex_comm, d.boundaryLeg, show (1 : Fin 3) ≠ 2 by decide, if_false] at h
  exact d.cut h

open GiventalRefinementPacket GiventalRefinementEnumeration GiventalRefinementTransport in
include d in
/-- There is no self-intersection term. The entire raw-basis pullback (with its
original orbit normalization) is supported by the two-edge refinement sum. -/
theorem rawBasis_transverse (hg : B.graph.totalGenus = H.graph.totalGenus) :
    rawBasis (TautologicalStratum.mk H rfl) B = (H.automorphismCount : ℚ) •
      ∑ x ∈ (candidates H).filter (fun x ↦ x.edgeCount = 2), coefficient x H B := by
  classical
  rw [GiventalSharedEdgeExpansion.rawBasis_eq_shared_add_transverse B
    (GiventalCoincidentSplit.boundary H d.outer d.only).edgeCount hg]
  rw [Finset.sum_eq_zero (fun a _ ↦ (d.not_iso a).elim), zero_add]

end Nested
end AxiomaticGW.GKM.GiventalNestedRefinement

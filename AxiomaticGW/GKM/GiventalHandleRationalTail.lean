/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseMultiplicity

/-! # An ordered elliptic handle against a separating divisor

The only common refinement of an irreducible genus-one divisor and a
separating genus-one divisor has a rational bridge and a loop at the former
elliptic vertex. Its contraction preserves the vertex carrying every old
marking. The result allows an unmarked elliptic side.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleRationalTail
open GiventalBoundaryContraction GiventalBoundaryLifts GiventalNodeOrbits GiventalBoundaryType
open GiventalRefinementEnumeration GiventalHandleTransverse GiventalRefinementHandleRealization
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} {B : OrderedBoundary S}

/-- The incidence and genera forced on an admitted refinement of the two divisors. -/
structure Profile (m : Maps G H) (f : VertexMap m) : Prop where
  edges : G.graph.edgeCount = 2
  vertices : G.graph.vertexCount = 2
  bijective : Function.Bijective f.toFun
  loop : ∀ b, G.graph.endpoint m.boundary.1 b = atFlag G m.boundary
  bridge : ∀ i, Function.Bijective (G.graph.endpoint (m.inputEdges i))
  rational : ∀ v, G.graph.genus v = 0
  genus : ∀ v, H.graph.genus (f.toFun v) = if v = atFlag G m.boundary then 1 else 0

/-- Both cells of the ordered cut remain rational, with the original labels on
their respective sides. The unique new loop accounts for the elliptic genus. -/
theorem profile (m : Maps G H) (f : VertexMap m) (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (hv : H.graph.vertexCount = 2) (he : H.graph.edgeCount = 1) (hg : H.graph.totalGenus = 1)
    (hb : B.graph.vertexCount = 1) : Profile m f := by
  classical
  have connected := connectedAway m k hb
  have bound := (orderedCut (G := G) m.boundary connected).graph.vertexCount_le_edgeCount_add_one
  change G.graph.vertexCount ≤ Fintype.card {j // j ≠ m.boundary.1} + 1 at bound
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at bound
  have low := Fintype.card_le_of_surjective f.toFun f.onto
  simp only [Fintype.card_fin, hv] at low
  have ec := m.edgeCount
  have ht : m.boundary.1 ∉ Set.range m.inputEdges := by
    intro ht
    rw [if_pos ht, he] at ec
    omega
  rw [if_neg ht, he] at ec
  change G.graph.edgeCount = 2 at ec
  have vc : G.graph.vertexCount = 2 := by omega
  have bij := (Fintype.bijective_iff_surjective_and_card f.toFun).mpr
    ⟨f.onto, by simp only [Fintype.card_fin, hv, vc]⟩
  have atEnd (b : Fin 2) : AtBoundary m (G.graph.endpoint m.boundary.1 b) := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have loop (b : Fin 2) : G.graph.endpoint m.boundary.1 b = atFlag G m.boundary :=
    bij.injective ((f.same _ _).mp ((fiber_iff m _ _).mpr
      (Or.inr ⟨ht,atEnd b,atEnd m.boundary.2⟩)))
  have bridge (i : Fin H.graph.edgeCount) :
      Function.Bijective (G.graph.endpoint (m.inputEdges i)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨input_endpoint_surjective m k hb i (fun j ↦ by
        apply Fin.ext; have := i.isLt; have := j.isLt; omega),
        by simp only [Fintype.card_fin, vc]⟩
  have genusG := (totalGenus m hc).trans hg
  simp only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, ec, vc] at genusG
  have zero (v : Vertex G) : G.graph.genus v = 0 := by
    have h := Finset.single_le_sum (f := G.graph.genus)
      (fun i (_ : i ∈ Finset.univ) ↦ Nat.zero_le _) (Finset.mem_univ v)
    omega
  refine ⟨ec,vc,bij,loop,bridge,zero,fun v ↦ ?_⟩
  obtain ⟨f',_,gen⟩ := hc
  obtain rfl := Subsingleton.elim f' f
  rw [← gen, VertexMap.arithmeticGenus_eq]
  simp only [zero, Finset.sum_const_zero, zero_add, ht, not_false_eq_true, true_and,
    loop 0, loop 1, and_true, bij.injective.eq_iff]
  by_cases h : v = atFlag G m.boundary
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end AxiomaticGW.GKM.GiventalHandleRationalTail

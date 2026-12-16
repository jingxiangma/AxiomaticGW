/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryContraction

/-!
# Orbit sums of contractions to a prescribed labelled stable graph

The connected fibres, old marking labels and local arithmetic genera of a contraction
are invariant under simultaneous changes of edge numbering of both decorated graphs.
This permits restricting the common-refinement orbit formula to actual contractions
to the input incidence and genus data.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalContractionOrbits
open MulAction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
variable {S U : Type} [Fintype S] [Fintype U]
variable {G : DecoratedStableGraph S} {H : DecoratedStableGraph U}

theorem renumber_input (p : Aut G × Aut H) (m : Maps G H) (t : Flag H) :
    (p • m).input (p.2 • t) = p.1 • m.input t := by
  change p.1 • m.input (p.2⁻¹ • p.2 • t) = _
  rw [inv_smul_smul]

theorem atFlag_smul (a : Aut G) (t : Flag G) :
    atFlag G (a • t) = a.graphIso.vertexEquiv (atFlag G t) :=
  (a.graphIso.endpoint_comm t.1 t.2).symm

theorem retained_edge (p : Aut G × Aut H) (m : Maps G H) (j : Fin G.graph.edgeCount) :
    p.1.graphIso.edgeEquiv j ∈ Set.range (p • m).inputEdges ↔ j ∈ Set.range m.inputEdges := by
  let t : Flag G := (j, 0)
  change (p.1 • t).1 ∈ Set.range (p • m).inputEdges ↔ t.1 ∈ Set.range m.inputEdges
  rw [← in_range_input, ← in_range_input]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨i, rfl⟩ := MulAction.surjective p.2 u
    exact ⟨i, MulAction.injective p.1 ((renumber_input p m i).symm.trans hu)⟩
  · rintro ⟨i, hi⟩
    exact ⟨p.2 • i, (renumber_input p m i).trans (congrArg (p.1 • ·) hi)⟩

private theorem atBoundary_iff (m : Maps G H) (v : Vertex G) :
    AtBoundary m v ↔ ∃ i : Fin 2, v = G.graph.endpoint m.boundary.1 i := by
  constructor
  · exact fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem atBoundary_renumber (p : Aut G × Aut H) (m : Maps G H) (v : Vertex G) :
    AtBoundary (p • m) (p.1.graphIso.vertexEquiv v) ↔ AtBoundary m v := by
  rw [atBoundary_iff, atBoundary_iff]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := (p.1.graphIso.branchEquiv m.boundary.1).surjective j
    exact ⟨i, p.1.graphIso.vertexEquiv.injective
      (hj.trans (p.1.graphIso.endpoint_comm m.boundary.1 i).symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p.1.graphIso.branchEquiv _ i, p.1.graphIso.endpoint_comm _ i⟩

theorem fiber_renumber (p : Aut G × Aut H) (m : Maps G H) (v w : Vertex G) :
    Fiber (p • m) (p.1.graphIso.vertexEquiv v) (p.1.graphIso.vertexEquiv w) ↔ Fiber m v w := by
  rw [fiber_iff, fiber_iff, p.1.graphIso.vertexEquiv.injective.eq_iff,
    atBoundary_renumber, atBoundary_renumber]
  change (_ = _ ∨ p.1.graphIso.edgeEquiv m.boundary.1 ∉ Set.range (p • m).inputEdges ∧ _) ↔ _
  rw [retained_edge]

/-- Transport the contraction on vertices using the actual vertex permutations of both graphs. -/
def renumberMap (p : Aut G × Aut H) {m : Maps G H} (f : VertexMap m) : VertexMap (p • m) where
  toFun v := p.2.graphIso.vertexEquiv (f.toFun (p.1.graphIso.vertexEquiv.symm v))
  incident := by
    intro u
    obtain ⟨i, rfl⟩ := MulAction.surjective p.2 u
    rw [renumber_input, atFlag_smul, Equiv.symm_apply_apply, f.incident, atFlag_smul]
  same := by
    intro v w
    obtain ⟨a, rfl⟩ := p.1.graphIso.vertexEquiv.surjective v
    obtain ⟨b, rfl⟩ := p.1.graphIso.vertexEquiv.surjective w
    rw [fiber_renumber, f.same, p.2.graphIso.vertexEquiv.injective.eq_iff,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  onto := p.2.graphIso.vertexEquiv.surjective.comp
    (f.onto.comp p.1.graphIso.vertexEquiv.symm.surjective)

theorem renumber_apply (p : Aut G × Aut H) {m : Maps G H} (f : VertexMap m) (v : Vertex G) :
    (renumberMap p f).toFun (p.1.graphIso.vertexEquiv v) =
      p.2.graphIso.vertexEquiv (f.toFun v) := by
  dsimp only [renumberMap]
  rw [Equiv.symm_apply_apply]

theorem verticesOver_map (p : Aut G × Aut H) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (renumberMap p f).verticesOver (p.2.graphIso.vertexEquiv w) =
      (f.verticesOver w).map p.1.graphIso.vertexEquiv.toEmbedding := by
  ext x
  obtain ⟨v, rfl⟩ := p.1.graphIso.vertexEquiv.surjective x
  rw [VertexMap.mem_verticesOver, renumber_apply, p.2.graphIso.vertexEquiv.injective.eq_iff]
  change _ ↔ p.1.graphIso.vertexEquiv.toEmbedding v ∈ _
  rw [Finset.mem_map', VertexMap.mem_verticesOver]

theorem omitted_endpoint (m : Maps G H) (f : VertexMap m) (j : Fin G.graph.edgeCount)
    (hj : j ∉ Set.range m.inputEdges) (b : Fin 2) :
    f.toFun (G.graph.endpoint j b) = f.toFun (G.graph.endpoint j 0) := by
  fin_cases b
  · rfl
  · exact (f.same _ _).mp (.single ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩)

theorem edgesOver_map (p : Aut G × Aut H) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (renumberMap p f).edgesOver (p.2.graphIso.vertexEquiv w) =
      (f.edgesOver w).map p.1.graphIso.edgeEquiv.toEmbedding := by
  ext x
  obtain ⟨j, rfl⟩ := p.1.graphIso.edgeEquiv.surjective x
  change _ ↔ p.1.graphIso.edgeEquiv.toEmbedding j ∈ _
  rw [Finset.mem_map', VertexMap.mem_edgesOver, VertexMap.mem_edgesOver, retained_edge]
  apply and_congr_right
  intro hj
  let b := (p.1.graphIso.branchEquiv j).symm 0
  have he : p.1.graphIso.vertexEquiv (G.graph.endpoint j b) =
      G.graph.endpoint (p.1.graphIso.edgeEquiv j) 0 := by
    rw [p.1.graphIso.endpoint_comm, Equiv.apply_symm_apply]
  rw [← he, renumber_apply, omitted_endpoint m f j hj b, p.2.graphIso.vertexEquiv.injective.eq_iff]

theorem arithmeticGenus_map (p : Aut G × Aut H) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (renumberMap p f).arithmeticGenus (p.2.graphIso.vertexEquiv w) = f.arithmeticGenus w := by
  simp only [VertexMap.arithmeticGenus, verticesOver_map, edgesOver_map, Finset.card_map,
    Finset.sum_map, Equiv.coe_toEmbedding, p.1.graphIso.genus_comm]

section Labels
variable {H : DecoratedStableGraph S}

private theorem contracts_map (p : Aut G × Aut H) (m : Maps G H) (hm : ContractsTo m) :
    ContractsTo (p • m) := by
  obtain ⟨f, hleg, hgen⟩ := hm
  refine ⟨renumberMap p f, fun s ↦ ?_, fun u ↦ ?_⟩
  · rw [← p.1.graphIso.legVertex_comm s, renumber_apply, hleg, p.2.graphIso.legVertex_comm]
  · obtain ⟨w, rfl⟩ := p.2.graphIso.vertexEquiv.surjective u
    rw [arithmeticGenus_map, hgen, p.2.graphIso.genus_comm]

/-- Eligibility as a contraction to the fixed labelled input graph is constant on orbits. -/
theorem contractsTo_smul (p : Aut G × Aut H) (m : Maps G H) :
    ContractsTo (p • m) ↔ ContractsTo m := by
  refine ⟨fun h ↦ ?_, contracts_map p m⟩
  simpa only [inv_smul_smul] using contracts_map p⁻¹ (p • m) h

open Classical in
/-- Each eligible common refinement is counted with the inverse order of the input
automorphisms which lift fixing the ordered boundary. Both graph numberings and original
labels, connected fibres and local genera enter this formula. -/
theorem contraction_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G H : DecoratedStableGraph S) (f : Maps G H → M)
    (hf : ∀ (p : Aut G × Aut H) x, f (p • x) = f x) :
    ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
      (∑ m : Maps G H with ContractsTo m, f m) =
      ∑ q : orbitRel.Quotient (Aut G × Aut H) (Maps G H) with ContractsTo q.out,
        (Nat.card (projection q.out).range : ℚ)⁻¹ • f q.out := by
  classical
  let w (m : Maps G H) := if ContractsTo m then f m else 0
  have hw (p : Aut G × Aut H) (m : Maps G H) : w (p • m) = w m := by
    simp only [w, contractsTo_smul, hf]
  rw [Finset.sum_filter, Finset.sum_filter]
  change _ • (∑ m, w m) = _
  rw [normalized_sum G H w hw]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : ContractsTo q.out
  · exact (congrArg (_ • ·) (if_pos h)).trans (if_pos h).symm
  · rw [show w q.out = 0 from if_neg h, smul_zero, if_neg h]

end Labels
end AxiomaticGW.GKM.GiventalContractionOrbits

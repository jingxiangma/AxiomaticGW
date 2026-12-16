/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverse

/-! # Multiplicities in the transverse handle sector

There are exactly two input branch identifications for each ordered choice of the
cut flag. The numbered operator retains these two evaluations separately when
the input decorations distinguish the branches.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleTransverse
open GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType GiventalNodeOrbits
open GiventalRefinementOrbits GiventalRefinementTransport
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- The unique edge distinct from a specified one in a two-edge graph. -/
def other {n : ℕ} (h : n = 2) (j : Fin n) : Fin n :=
  (finCongr h).symm (Equiv.swap 0 1 (finCongr h j))

private theorem eq_other {n : ℕ} (h : n = 2) (i j : Fin n) :
    i = other h j ↔ i ≠ j := by
  subst n
  exact (show ∀ i j : Fin 2, i = Equiv.swap 0 1 j ↔ i ≠ j by decide +kernel) i j

/-- The unique edge of the one-edge input. -/
def singleEdge (h : H.graph.edgeCount = 1) : Fin H.graph.edgeCount :=
  ⟨0, by omega⟩

/-- With two edges in the source and one in the input, the selected boundary flag
forces the edge of the input. Its branch numbering is the remaining choice. -/
def twoEdgeMap (hg : G.graph.edgeCount = 2) (hh : H.graph.edgeCount = 1)
    (t : Flag G) (σ : Equiv.Perm (Fin 2)) : Maps G H where
  boundary := t
  input := {
    toFun := fun u ↦ (other hg t.1, σ u.2)
    inj' := fun u v h ↦ Prod.ext (by apply Fin.ext; have := u.1.isLt; have := v.1.isLt; omega)
      (σ.injective (congrArg Prod.snd h)) }
  paired := fun u ↦ Prod.ext rfl ((show ∀ (p : Equiv.Perm (Fin 2)) (b : Fin 2),
    p (Equiv.swap 0 1 b) = Equiv.swap 0 1 (p b) by decide +kernel) σ u.2)
  cover := fun j ↦ by
    by_cases eq : j = t.1
    · exact Or.inl eq
    · exact Or.inr ⟨(singleEdge hh,0), ((eq_other hg j t.1).mpr eq).symm⟩

/-- Every lift in the two-edge sector is transverse. -/
theorem transverse_of_two (m : Maps G H) (hg : G.graph.edgeCount = 2)
    (hh : H.graph.edgeCount = 1) : m.boundary.1 ∉ Set.range m.inputEdges := by
  classical
  intro h
  have count := m.edgeCount
  rw [if_pos h, hh, hg] at count
  contradiction

/-- Parametrization by the selected boundary flag and input branch permutation. -/
def twoEdgeEquiv (hg : G.graph.edgeCount = 2) (hh : H.graph.edgeCount = 1) :
    Flag G × Equiv.Perm (Fin 2) ≃ Maps G H where
  toFun p := twoEdgeMap hg hh p.1 p.2
  invFun m := (m.boundary, inputBranches m (singleEdge hh))
  left_inv p := Prod.ext rfl (Equiv.ext (fun _ ↦ rfl))
  right_inv m := by
    apply Maps.ext
    · rfl
    ext u : 1
    apply Prod.ext
    · change other hg m.boundary.1 = (m.input u).1
      rw [m.input_edge]
      exact ((eq_other hg _ _).mpr (fun e ↦ transverse_of_two m hg hh ⟨u.1,e⟩)).symm
    · change (m.input (singleEdge hh, u.2)).2 = (m.input u).2
      have eq : singleEdge hh = u.1 := by
        apply Fin.ext
        have h := u.1.isLt
        change 0 = u.1.val
        omega
      rw [eq]

theorem card_twoEdgeMaps (hg : G.graph.edgeCount = 2) (hh : H.graph.edgeCount = 1) :
    Fintype.card (Maps G H) = 8 := by
  rw [← Fintype.card_congr (twoEdgeEquiv hg hh)]
  change Fintype.card ((Fin G.graph.edgeCount × Fin 2) × Equiv.Perm (Fin 2)) = 8
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin, hg]
  decide

open Classical in
/-- The finite common-refinement coefficient with all eight ordered identifications
and the original graph automorphism factors. -/
theorem numbered_twoEdge (B : OrderedBoundary S) (hg : G.graph.edgeCount = 2)
    (hh : H.graph.edgeCount = 1) :
    numbered G H B =
      ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
        ∑ t : Flag G, ∑ σ : Equiv.Perm (Fin 2),
          let m := twoEdgeMap hg hh t σ
          if ContractsTo m ∧ Nonempty (B.Contraction t) then markedContribution m else 0 := by
  classical
  rw [numbered, Finset.sum_filter]
  congr 1
  rw [← (twoEdgeEquiv hg hh).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem singleton_eq {n : ℕ} (hn : n = 1) (v w : Fin n) : v = w := by
  subst n
  exact Subsingleton.elim _ _

private theorem spans (sh : Shape G.graph) (j : Fin G.graph.edgeCount) :
    Function.Surjective (G.graph.endpoint j) := by
  rcases sh.2 with one | ⟨_,par⟩
  · exact fun v ↦ ⟨0,singleton_eq one _ v⟩
  · exact (par j).surjective

private theorem fibre_genus (sh : Shape G.graph) {Γ : StableGraphCode S}
    (hv : Γ.vertexCount = 1) (he : Γ.edgeCount = 1) (hg : G.graph.totalGenus = Γ.totalGenus)
    (w : Fin Γ.vertexCount) :
    (∑ v, G.graph.genus v) + (2 - G.graph.vertexCount) = Γ.genus w := by
  have sum : (∑ x, Γ.genus x) = Γ.genus w :=
    Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun x _ ne ↦ (ne (singleton_eq hv x w)).elim)
  simp only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, sh.1, hv, he, sum] at hg
  rcases sh.2 with h | ⟨h,_⟩ <;> omega

/-- Each of the eight flag identifications contracts to both prescribed one-vertex
targets as soon as the (two-loop or parallel) incidence and arithmetic genera agree. -/
theorem eligible (sh : Shape G.graph) (m : Maps G H) (B : OrderedBoundary S)
    (hv : H.graph.vertexCount = 1) (he : H.graph.edgeCount = 1) (hb : B.graph.vertexCount = 1)
    (gh : G.graph.totalGenus = H.graph.totalGenus) (gb : G.graph.totalGenus = B.graph.totalGenus) :
    ContractsTo m ∧ Nonempty (B.Contraction m.boundary) := by
  classical
  have ht := transverse_of_two m sh.1 he
  have atBoundary (v : Vertex G) : AtBoundary m v := by
    obtain ⟨b,rfl⟩ := spans sh m.boundary.1 v
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f : VertexMap m := {
    toFun := fun _ ↦ atFlag H (singleEdge he,0)
    incident := fun _ ↦ singleton_eq hv _ _
    same := fun v w ↦ ⟨fun _ ↦ rfl,
      fun _ ↦ (fiber_iff m v w).mpr (Or.inr ⟨ht, atBoundary v, atBoundary w⟩)⟩
    onto := fun w ↦ ⟨atFlag G m.boundary, singleton_eq hv _ w⟩ }
  constructor
  · refine ⟨f, fun _ ↦ singleton_eq hv _ _, fun w ↦ ?_⟩
    have vs : f.verticesOver w = Finset.univ := by
      ext v
      simp only [f.mem_verticesOver, Finset.mem_univ, iff_true]
      exact singleton_eq hv _ _
    have es : f.edgesOver w = {m.boundary.1} := by
      ext j
      rw [f.mem_edgesOver, Finset.mem_singleton]
      exact ⟨fun h ↦ (m.jointCover j).resolve_right h.1,
        fun e ↦ ⟨e ▸ ht, singleton_eq hv _ _⟩⟩
    rw [VertexMap.arithmeticGenus, vs, es, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin]
    exact fibre_genus sh hv he gh w
  · let i := m.inputEdges (singleEdge he)
    have hi : i ≠ m.boundary.1 := fun h ↦ ht ⟨singleEdge he,h⟩
    have away : G.graph.ConnectedAway m.boundary.1 := by
      intro v w
      obtain ⟨a,rfl⟩ := spans sh i v
      obtain ⟨b,rfl⟩ := spans sh i w
      fin_cases a <;> fin_cases b
      · exact .refl
      · exact .single ⟨⟨i,hi⟩,Or.inl ⟨rfl,rfl⟩⟩
      · exact .single ⟨⟨i,hi⟩,Or.inr ⟨rfl,rfl⟩⟩
      · exact .refl
    let p (_ : Vertex G) := B.graph.endpoint B.edge B.first
    refine ⟨{ vertex := p
              onto := fun w ↦ ⟨atFlag G m.boundary, singleton_eq hb _ w⟩
              same := fun v w ↦ ⟨fun _ ↦ rfl, fun _ ↦ away v w⟩
              first := rfl
              second := singleton_eq hb _ _
              markings := fun _ ↦ singleton_eq hb _ _
              genera := fun w ↦ ?_ }⟩
    have vs : (Finset.univ.filter fun v ↦ p v = w) = Finset.univ :=
      Finset.filter_true_of_mem (fun v _ ↦ singleton_eq hb _ _)
    have es : (Finset.univ.filter (fun j ↦ j ≠ m.boundary.1 ∧
        p (G.graph.endpoint j 0) = w)) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨a,rfl⟩ := (m.jointCover j).resolve_left h.1
        exact congrArg m.inputEdges (singleton_eq he _ _)
      · rintro rfl
        exact ⟨hi, singleton_eq hb _ _⟩
    simp only [OrderedBoundary.genusOver, vs, es, Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
    exact fibre_genus sh hb B.edgeCount gb w

open GiventalRefinementTerms GiventalRefinementDecoration

/-- Bare transverse inputs transfer the constant polynomial one, hence contribute
their marked incidence once for each permitted branch identification. -/
theorem bareContribution (Γ : StableGraphCode S) (m : Maps G (bare Γ)) (f : VertexMap m)
    (ht : m.boundary.1 ∉ Set.range m.inputEdges) :
    markedContribution m = Finsupp.single (term G m.boundary 0) 1 := by
  classical
  have poly : polynomial m f = 1 := by
    rw [polynomial, transfer, excess, if_neg ht, mul_one]
    simp only [monomial, bare, Pi.zero_apply,
      pow_zero, Finset.prod_const_one, Finsupp.prod_zero_index, mul_one]
  rw [markedContribution_eq m f, collect, poly]
  simp only [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one,
    if_true]

/-- For a bare irreducible divisor, two branch permutations at each fixed
cut flag yield exactly two copies of the same marked class, before the
displayed output and input automorphism normalizations. -/
theorem numbered_bare (Γ : StableGraphCode S) (B : OrderedBoundary S) (sh : Shape G.graph)
    (hv : Γ.vertexCount = 1) (he : Γ.edgeCount = 1) (hb : B.graph.vertexCount = 1)
    (gh : G.graph.totalGenus = Γ.totalGenus) (gb : G.graph.totalGenus = B.graph.totalGenus) :
    numbered G (bare Γ) B =
      ((G.automorphismCount : ℚ) * ((bare Γ).automorphismCount : ℚ))⁻¹ •
        ∑ t : Flag G, (2 : ℕ) • Finsupp.single (term G t 0) (1 : ℚ) := by
  classical
  rw [numbered_twoEdge B sh.1 he]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have value (σ : Equiv.Perm (Fin 2)) :
      let m := twoEdgeMap (H := bare Γ) sh.1 he t σ
      (if ContractsTo m ∧ Nonempty (B.Contraction t) then markedContribution m else 0) =
        Finsupp.single (term G t 0) 1 := by
    let m := twoEdgeMap (H := bare Γ) sh.1 he t σ
    have h := eligible sh m B hv he hb gh gb
    obtain ⟨f,_⟩ := h.1
    exact (if_pos h).trans (bareContribution Γ m f (transverse_of_two m sh.1 he))
  simp_rw [value]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Regluing the normalized labelled divisor produces an incidence of parallel shape. -/
theorem labelled_shape (n : ℕ) (e : GiventalEllipticSelfPullback.Old n ≃ S)
    (i : GiventalEllipticSelfPullback.Index n) :
    Shape (GiventalEllipticSelfPullback.labelled n e i).expression.nonseparating.graph.graph := by
  obtain ⟨edges,vertices,diff⟩ := GiventalEllipticSelfPullback.parallel_edges n e i
  refine ⟨edges, Or.inr ⟨vertices, fun j ↦ ?_⟩⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, by simp only [Fintype.card_fin]; rfl⟩
  intro a b eq
  have neq := diff j
  fin_cases a <;> fin_cases b
  · rfl
  · exact (neq eq).elim
  · exact (neq eq.symm).elim
  · rfl

/-- Each index in the independently derived geometric genus-one formula actually
gives an eligible two-edge incidence in the formal enumeration. -/
theorem labelled_candidate (n : ℕ) (e : GiventalEllipticSelfPullback.Old n ≃ S)
    (i : GiventalEllipticSelfPullback.Index n) (B : OrderedBoundary S)
    (hv : H.graph.vertexCount = 1) (he : H.graph.edgeCount = 1) (hb : B.graph.vertexCount = 1)
    (gh : H.graph.totalGenus = 1) (gb : B.graph.totalGenus = 1) :
    let x := (GiventalEllipticSelfPullback.labelled n e i).expression.nonseparating
    let g := x.graph
    TautologicalStratum.mk (bare g.graph) (x.graph_totalGenus.trans gh.symm) ∈
      GiventalRefinementEnumeration.candidates H ∧
        ∀ m : Maps g H, ContractsTo m ∧ Nonempty (B.Contraction m.boundary) := by
  let x := (GiventalEllipticSelfPullback.labelled n e i).expression.nonseparating
  let g := x.graph
  have sh : Shape g.graph := labelled_shape n e i
  have allLift (m : Maps g H) := eligible sh m B hv he hb
    (x.graph_totalGenus.trans gh.symm) (x.graph_totalGenus.trans gb.symm)
  let edge : Fin g.graph.edgeCount := ⟨0, by have := sh.1; omega⟩
  let m := twoEdgeMap (G := g) sh.1 he (edge,0) (Equiv.refl _)
  exact ⟨GiventalRefinementEnumeration.eligible_mem m (allLift m).1, allLift⟩

end AxiomaticGW.GKM.GiventalHandleTransverse

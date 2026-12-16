/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementTransport
public import AxiomaticGW.GKM.GiventalRefinementDegree
public import AxiomaticGW.Tautological.GraphEnumeration

/-!
# All underlying graphs in an ordered boundary refinement

The graph search uses one bare labelled incidence class per isomorphism class at the
input genus. A one-edge boundary allows at most one edge in addition to the input
edges. Connected fibres conserve arithmetic genus. These facts bound the search
before any polynomial decorations are expanded.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementEnumeration
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementTransport
open MulAction
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

private theorem local_bound (m : Maps G H) (f : VertexMap m) (w : Vertex H) :
    (f.verticesOver w).card ≤ (f.edgesOver w).card + 1 := by
  classical
  let e := m.boundary.1
  let v := G.graph.endpoint e 0
  let u := G.graph.endpoint e 1
  by_cases h : e ∉ Set.range m.inputEdges ∧ f.toFun v = w
  · have hv : f.verticesOver w = {v, u} := h.2 ▸ f.verticesOver_boundary h.1
    have he : e ∈ f.edgesOver w := (f.mem_edgesOver _ _).2 h
    have hp := Finset.card_pos.mpr ⟨e, he⟩
    rw [hv]
    have hl := Finset.card_insert_le v ({u} : Finset _)
    rw [Finset.card_singleton] at hl
    omega
  · suffices ht : (f.verticesOver w).card ≤ 1 by omega
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hxw := (f.mem_verticesOver _ _).1 hx
    have hyw := (f.mem_verticesOver _ _).1 hy
    have hxy := (fiber_iff m x y).1 ((f.same x y).2 (hxw.trans hyw.symm))
    rcases hxy with eq | ⟨hne, hxend, _⟩
    · exact eq
    · exfalso
      apply h ⟨hne, ?_⟩
      have hxv := (f.same _ _).mp ((fiber_iff m x v).2 (Or.inr ⟨hne, hxend, Or.inl rfl⟩))
      exact hxv.symm.trans hxw

open Classical in
private theorem edge_fibres (m : Maps G H) (f : VertexMap m) :
    (∑ w, (f.edgesOver w).card) = if m.boundary.1 ∈ Set.range m.inputEdges then 0 else 1 := by
  classical
  have eqn (w : Vertex H) : f.edgesOver w =
      if m.boundary.1 ∉ Set.range m.inputEdges ∧ f.toFun (G.graph.endpoint m.boundary.1 0) = w
      then {m.boundary.1} else ∅ := by
    ext j
    rw [f.mem_edgesOver]
    split_ifs with hw
    · rw [Finset.mem_singleton]
      exact ⟨fun h ↦ (m.jointCover j).resolve_right h.1, fun h ↦ h ▸ hw⟩
    · simp only [Finset.notMem_empty, iff_false]
      intro h
      have hj := (m.jointCover j).resolve_right h.1
      exact hw (hj ▸ h)
  by_cases he : m.boundary.1 ∈ Set.range m.inputEdges
  · simp only [eqn, he, not_true_eq_false, false_and, if_false, Finset.card_empty,
      Finset.sum_const_zero, if_true]
  · simp only [eqn, he, not_false_eq_true, true_and, if_false]
    simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_empty,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The connected contracted fibres have the full arithmetic genus of the input
after summing over vertices and accounting for retained edges. -/
theorem totalGenus (m : Maps G H) (hc : ContractsTo m) :
    G.graph.totalGenus = H.graph.totalGenus := by
  classical
  obtain ⟨f, _, hg⟩ := hc
  have loc (w : Vertex H) : H.graph.genus w + (f.verticesOver w).card =
      (∑ v ∈ f.verticesOver w, G.graph.genus v) + (f.edgesOver w).card + 1 := by
    rw [← hg, VertexMap.arithmeticGenus]
    have := local_bound m f w
    omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ ↦ loc w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  have hvc : (∑ w, (f.verticesOver w).card) = G.graph.vertexCount := by
    simpa only [VertexMap.verticesOver, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := f.toFun) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hgen : (∑ w, ∑ v ∈ f.verticesOver w, G.graph.genus v) = ∑ v, G.graph.genus v :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hvc, hgen, edge_fibres] at h
  have he := m.edgeCount
  have hav := G.graph.vertexCount_le_edgeCount_add_one
  have hbv := H.graph.vertexCount_le_edgeCount_add_one
  unfold StableGraphCode.totalGenus StableGraphCode.firstBetti
  have balance (v w e d g k z : ℕ) (hv : v ≤ e + 1) (hw : w ≤ d + 1)
      (heq : e = d + z) (hgenus : k + v = (g + z) + w) :
      g + (e + 1 - v) = k + (d + 1 - w) := by omega
  exact balance _ _ _ _ _ _ _ hav hbv he h

/-- Erasing decorations sends an incidence isomorphism to a decorated graph isomorphism. -/
def bareIso {Γ Δ : StableGraphCode S} (a : Γ.Iso Δ) : (bare Γ).Iso (bare Δ) where
  graphIso := a
  legPsiPower_comm _ := rfl
  kappaPower_comm _ _ := rfl
  halfEdgePsiPower_comm _ _ := rfl

/-- Discard all decorations before the outer graph search. -/
def bareClass {g : ℕ} (x : TautologicalStratum g S) : TautologicalStratum g S :=
  Quotient.liftOn x (fun P ↦ TautologicalStratum.mk (bare P.1.graph) P.2) fun _ _ ⟨a⟩ ↦
    Quotient.sound ⟨bareIso a.graphIso⟩

theorem bare_codimension (Γ : StableGraphCode S) : (bare Γ).codimension = Γ.edgeCount := by
  simp [bare, DecoratedStableGraph.codimension, DecoratedStableGraph.kappaCodimension,
    DecoratedStableGraph.legPsiCodimension, DecoratedStableGraph.halfEdgePsiCodimension]

open Classical in
/-- Bare incidence classes with fixed arithmetic genus, labels and edge budget. -/
def incidences (S : Type) [Fintype S] (g d : ℕ) : Finset (TautologicalStratum g S) :=
  (TautologicalStratum.boundedStrata S g d).image bareClass

/-- Finite set of bare incidences of the input genus and arity, including all possible
minimal common refinements of the specified ordered one-edge boundary. -/
def candidates (H : DecoratedStableGraph S) : Finset (TautologicalStratum H.graph.totalGenus S) :=
  incidences S H.graph.totalGenus (H.graph.edgeCount + 1)

/-- Every actual contraction occurs in the finite incidence search. -/
theorem eligible_mem (m : Maps G H) (hc : ContractsTo m) :
    TautologicalStratum.mk (bare G.graph) (totalGenus (G := G) (H := H) m hc) ∈ candidates H := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨TautologicalStratum.mk (bare G.graph) (totalGenus (G := G) (H := H) m hc), ?_, rfl⟩
  apply TautologicalStratum.mk_mem_boundedStrata
  rw [bare_codimension]
  have h := m.edgeCount
  split_ifs at h <;> omega

/-- The normalized coefficient of a bare incidence as a function on its quotient. -/
def coefficient {g : ℕ} (x : TautologicalStratum g S) (H : DecoratedStableGraph S)
    (B : OrderedBoundary S) : MarkedClass S →₀ ℚ :=
  Quotient.liftOn x (fun P ↦ numbered (bare P.1.graph) H B) fun _ _ ⟨a⟩ ↦
    numbered_iso (bareIso a.graphIso) (DecoratedStableGraph.Iso.refl H) B

/-- The full finite combinatorial refinement sum, valued in the free rational
module on ordered marked decorated graph isomorphism classes. -/
def expansion (H : DecoratedStableGraph S) (B : OrderedBoundary S) : MarkedClass S →₀ ℚ :=
  ∑ x ∈ candidates H, coefficient x H B

/-- Transport of the actual input decorations and their automorphism normalizer. -/
theorem coefficient_iso {g : ℕ} (x : TautologicalStratum g S) {K : DecoratedStableGraph S}
    (a : H.Iso K) (B : OrderedBoundary S) : coefficient x H B = coefficient x K B := by
  induction x using Quotient.inductionOn with
  | _ P => exact numbered_iso (DecoratedStableGraph.Iso.refl (bare P.1.graph)) a B

/-- The operation on an input stratum quotient; neither graph presentation is an
external parameter. The same marked output retains the ordering of the given boundary. -/
def onStratum {g : ℕ} (y : TautologicalStratum g S) (B : OrderedBoundary S) : MarkedClass S →₀ ℚ :=
  ∑ x ∈ incidences S g (y.edgeCount + 1),
    Quotient.liftOn y (fun P ↦ coefficient x P.1 B) fun _ _ ⟨a⟩ ↦ coefficient_iso x a B

theorem onStratum_mk (H : DecoratedStableGraph S) (B : OrderedBoundary S) :
    onStratum (TautologicalStratum.mk H rfl) B = expansion H B := rfl

open Classical in
/-- Expanding each candidate into its genuine simultaneous isomorphism orbits reproduces
the full sum. A missing input contraction or incompatible boundary contributes zero. -/
theorem expansion_orbits (H : DecoratedStableGraph S) (B : OrderedBoundary S) :
    expansion H B = ∑ x ∈ candidates H,
      let G := bare x.out.1.graph
      ∑ q : orbitRel.Quotient (Aut G × Aut H) (Maps G H) with
        ContractsTo q.out ∧ Nonempty (B.Contraction q.out.boundary),
          (Nat.card (projection q.out).range : ℚ)⁻¹ • markedContribution q.out := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  have h : coefficient x H B = numbered (bare x.out.1.graph) H B := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [h]
  exact formal_sum x.out.1.graph H B

/-- The ambient codimension of an oriented, decorated refinement class before cutting. -/
def markedCodimension (x : MarkedClass S) : ℕ :=
  Quotient.liftOn x (fun P ↦ P.graph.codimension) fun _ _ ⟨a, _⟩ ↦ a.codimension_eq

private theorem collect_at (m : Maps G H) (f : VertexMap m) (q : MarkedClass S)
    (h : markedCodimension q ≠ H.codimension + 1) : collect m f q = 0 := by
  classical
  unfold collect
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finsupp.single_eq_of_ne
  intro ht
  apply h
  rw [ht]
  exact GiventalRefinementDegree.codimension m f u hu

private theorem numbered_at (G H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (q : MarkedClass S)
    (h : markedCodimension q ≠ H.codimension + 1) : numbered G H B q = 0 := by
  classical
  unfold numbered
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
  suffices hz : (∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
      markedContribution m q) = 0 by rw [hz, smul_zero]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨⟨f, _, _⟩, _⟩ := (Finset.mem_filter.mp hm).2
  rw [markedContribution_eq m f]
  exact collect_at m f q h

/-- Cancellation and orbit grouping preserve codimension throughout the full finite
sum. Its support consists exclusively of marked graphs in ambient degree one higher
than the input. -/
theorem support_codimension (H : DecoratedStableGraph S) (B : OrderedBoundary S) (q : MarkedClass S)
    (hq : q ∈ (expansion H B).support) : markedCodimension q = H.codimension + 1 := by
  classical
  by_contra h
  apply (Finsupp.mem_support_iff.mp hq)
  unfold expansion
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro x _
  induction x using Quotient.inductionOn with
  | _ P => exact numbered_at (bare P.1.graph) H B q h

end AxiomaticGW.GKM.GiventalRefinementEnumeration

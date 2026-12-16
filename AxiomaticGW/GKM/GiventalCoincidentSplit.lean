/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCrossedRefinement
public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
public import AxiomaticGW.GKM.GiventalSharedEdgeExpansion

/-! # Coincident separating edges with marked components

If a one-edge input and the prescribed boundary have identical labelled incidence
and genera, markings or the unique positive-genus component distinguish its sides. A second edge
of the same boundary type would isolate an unmarked rational vertex of valence
at most two, contrary to stability.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCoincidentSplit

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementEnumeration GiventalRefinementOrbits GiventalRefinementTransport
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Choose the order of the two branches of the unique input edge. -/
def boundary (H : DecoratedStableGraph S) (t : Flag H) (one : ∀ j, j = t.1) :
    OrderedBoundary S := ⟨H.graph, t.1, t.2, one⟩

/-- Each component can be identified by an old marking or by carrying all the
positive vertex genus. These alternatives allow an unmarked positive-genus main
component in the rational-tail self-intersection. -/
def Anchored (H : DecoratedStableGraph S) : Prop :=
  ∀ w : Vertex H, (∃ s, H.graph.legVertex s = w) ∨
    (0 < H.graph.genus w ∧ ∀ v, v ≠ w → H.graph.genus v = 0)

theorem anchored_of_marked (H : DecoratedStableGraph S)
    (h : Function.Surjective H.graph.legVertex) : Anchored H := fun w ↦ Or.inl (h w)

/-- For a separating rational tail the rational side is marked by stability.
An unmarked complementary side is recovered by its positive genus. -/
theorem anchored_of_rational (H : DecoratedStableGraph S) (t : Flag H) (one : ∀ j, j = t.1)
    (z : Vertex H) (hz : H.graph.genus z = 0) : Anchored H := by
  classical
  have edges : H.graph.edgeCount = 1 := (boundary H t one).edgeCount
  have bound := H.graph.vertexCount_le_edgeCount_add_one
  rw [edges] at bound
  intro w
  by_cases hw : ∃ s, H.graph.legVertex s = w
  · exact Or.inl hw
  have empty : IsEmpty {s : S // H.graph.legVertex s = w} := ⟨fun s ↦ hw ⟨s, s.property⟩⟩
  have stable := H.graph.stable w
  rw [Fintype.card_eq_zero_iff.mpr empty] at stable
  have flags := Fintype.card_subtype_le (fun p : Fin H.graph.edgeCount × Fin 2 ↦
    H.graph.endpoint p.1 p.2 = w)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at flags
  have pos : 0 < H.graph.genus w := by omega
  refine Or.inr ⟨pos, fun v hv ↦ ?_⟩
  have wz : w.val ≠ z.val := fun h ↦ pos.ne' ((congrArg H.graph.genus (Fin.ext h)).trans hz)
  have vw : v.val ≠ w.val := fun h ↦ hv (Fin.ext h)
  have h₁ := w.isLt
  have h₂ := z.isLt
  have h₃ := v.isLt
  have vz : v = z := Fin.ext (by omega)
  exact vz ▸ hz

private theorem branches {V : Type*} (p : Fin 2 → V) (b : Fin 2)
    (h : p b ≠ p (Equiv.swap 0 1 b)) : Function.Injective p := by
  fin_cases b <;> intro i j eq <;> fin_cases i <;> fin_cases j <;>
    first | rfl | exact (h eq).elim | exact (h eq.symm).elim

/-- In a transverse common refinement of two copies of the same marked split,
each edge has distinct endpoints. Off-diagonal vertices therefore have no
markings and at most two incident flags, so stability forces positive genus. -/
private theorem positive_off_diagonal {t : Flag H} {one : ∀ j, j = t.1}
    (sep : atFlag H t ≠ atFlag H (mate t)) (m : Maps G H) (f : VertexMap m)
    (marks : ∀ s, f.toFun (G.graph.legVertex s) = H.graph.legVertex s)
    (k : (boundary H t one).Contraction m.boundary)
    (transverse : m.boundary.1 ∉ Set.range m.inputEdges) (v : Vertex G)
    (hv : f.toFun v ≠ k.vertex v) : 0 < G.graph.genus v := by
  classical
  have retained : atFlag G (m.input t) ≠ atFlag G (mate (m.input t)) := by
    rw [← m.paired]
    intro h
    exact sep ((f.incident t).symm.trans ((congrArg f.toFun h).trans (f.incident (mate t))))
  have distinguished : atFlag G m.boundary ≠ atFlag G (mate m.boundary) := fun h ↦
    sep (k.first.symm.trans ((congrArg k.vertex h).trans k.second))
  have noLoop (j : Fin G.graph.edgeCount) : Function.Injective (G.graph.endpoint j) := by
    rcases m.jointCover j with rfl | ⟨i, rfl⟩
    · exact branches _ _ distinguished
    · rw [one i, ← m.input_edge t]
      exact branches _ _ retained
  have legs : IsEmpty {s : S // G.graph.legVertex s = v} := ⟨fun s ↦
    hv (s.property ▸ (marks s.val).trans (k.markings s.val).symm)⟩
  let project (p : {p : Fin G.graph.edgeCount × Fin 2 // G.graph.endpoint p.1 p.2 = v}) := p.val.1
  have inj : Function.Injective project := by
    rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ eq
    change i = j at eq
    subst j
    exact Subtype.ext (Prod.ext rfl (noLoop i (ha.trans hb.symm)))
  have valence := Fintype.card_le_of_injective project inj
  rw [Fintype.card_fin] at valence
  have stable := G.graph.stable v
  have ec := m.edgeCount
  have he : H.graph.edgeCount = 1 := (boundary H t one).edgeCount
  rw [if_neg transverse, he] at ec
  rw [Fintype.card_eq_zero_iff.mpr legs] at stable
  omega

/-- Every admissible common refinement of this self-boundary uses the input
edge for the prescribed node, for arbitrary genera on the two marked sides. -/
theorem shared {t : Flag H} {one : ∀ j, j = t.1}
    (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H)
    (m : Maps G H) (hc : ContractsTo m) (k : (boundary H t one).Contraction m.boundary) :
    m.boundary.1 ∈ Set.range m.inputEdges := by
  classical
  by_contra transverse
  obtain ⟨f, marks, genera⟩ := hc
  have distinguished : k.vertex (atFlag G m.boundary) ≠ k.vertex (atFlag G (mate m.boundary)) :=
    fun h ↦ sep (k.first.symm.trans (h.trans k.second))
  have ends := branches (G.graph.endpoint m.boundary.1) m.boundary.2
    (fun h ↦ distinguished (congrArg k.vertex h))
  have different : G.graph.endpoint m.boundary.1 0 ≠ G.graph.endpoint m.boundary.1 1 :=
    fun h ↦ Fin.zero_ne_one (ends h)
  have row (w : Vertex H) : ∑ v ∈ f.verticesOver w, G.graph.genus v = H.graph.genus w := by
    simpa only [f.arithmeticGenus_eq, different, and_false, if_false, Nat.add_zero] using genera w
  let col (w : Vertex H) := Finset.univ.filter (fun v ↦ k.vertex v = w)
  have col_le (w : Vertex H) : ∑ v ∈ col w, G.graph.genus v ≤ H.graph.genus w := by
    calc _ ≤ (boundary H t one).genusOver m.boundary k.vertex w := Nat.le_add_right _ _
         _ = _ := k.genera w
  have col_eq (w : Vertex H) : ∑ v ∈ col w, G.graph.genus v = H.graph.genus w := by
    by_contra hn
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ col_le i)
      ⟨w, Finset.mem_univ _, lt_of_le_of_ne (col_le w) hn⟩
    have cols : (∑ i, ∑ v ∈ col i, G.graph.genus v) = ∑ v, G.graph.genus v :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have rows : (∑ i, ∑ v ∈ f.verticesOver i, G.graph.genus v) = ∑ v, G.graph.genus v :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    simp only [row] at rows
    omega
  have diagonal (w : Vertex H) : ∃ v, f.toFun v = w ∧ k.vertex v = w := by
    rcases anchors w with ⟨s, hs⟩ | ⟨pos, others⟩
    · exact ⟨_, (marks s).trans hs, (k.markings s).trans hs⟩
    · obtain ⟨v, hv, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((row w).trans_ne pos.ne')
      refine ⟨v, (f.mem_verticesOver _ _).mp hv, ?_⟩
      by_contra other
      have belongs : v ∈ col (k.vertex v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have lower := Finset.single_le_sum (fun i (_ : i ∈ col (k.vertex v)) ↦
        Nat.zero_le (G.graph.genus i)) belongs
      exact nonzero (Nat.eq_zero_of_le_zero ((lower.trans (col_le _)).trans (others _ other).le))
  have aligned (v : Vertex G) : f.toFun v = k.vertex v := by
    by_contra hv
    have unique (u : Vertex G) (hu : f.toFun u ≠ k.vertex u) :
        f.toFun u = f.toFun (G.graph.endpoint m.boundary.1 0) := by
      obtain ⟨d, fd, kd⟩ := diagonal (f.toFun u)
      exact GiventalCrossedRefinement.split_fibre f k fd.symm (kd ▸ Ne.symm hu)
    let w := f.toFun v
    have sub : col w ⊆ f.verticesOver w := by
      intro u hu
      have ku := (Finset.mem_filter.mp hu).2
      apply (f.mem_verticesOver w u).mpr
      by_contra fu
      exact fu ((unique u (fun eq ↦ fu (eq.trans ku))).trans (unique v hv).symm)
    have hvcol : v ∉ col w := fun h ↦ hv ((Finset.mem_filter.mp h).2).symm
    have lt := Finset.sum_lt_sum_of_subset sub ((f.mem_verticesOver w v).mpr rfl) hvcol
      (positive_off_diagonal sep m f marks k transverse v hv) (fun _ _ _ ↦ Nat.zero_le _)
    rw [row, col_eq] at lt
    exact (lt_irrefl _ lt)
  have at_boundary (b : Fin 2) : AtBoundary m (G.graph.endpoint m.boundary.1 b) := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  have together := (f.same (atFlag G m.boundary) (atFlag G (mate m.boundary))).mp
    ((fiber_iff m _ _).mpr (Or.inr ⟨transverse, at_boundary _, at_boundary _⟩))
  exact distinguished ((aligned _).symm.trans (together.trans (aligned _)))

/-- On its own marked separating boundary the full expansion of the decorated
one-edge graph is its sole numbered incidence with the prescribed orientation. -/
theorem expansion_eq_numbered (H : DecoratedStableGraph S) (t : Flag H) (one : ∀ j, j = t.1)
    (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H) :
    expansion H (boundary H t one) = numbered (bare H.graph) H (boundary H t one) := by
  apply GiventalCorollaIncidenceSum.expansion_eq_numbered_of_single_edge H _ rfl
  intro G m hc k j
  obtain ⟨e, he⟩ := shared sep anchors m hc k
  rcases m.jointCover j with hj | ⟨i, hi⟩
  · exact hj
  · exact hi.symm.trans ((congrArg m.inputEdges ((one i).trans (one e).symm)).trans he)

private theorem iso_eq_refl (t : Flag H) (one : ∀ j, j = t.1)
    (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H)
    (i : H.graph.Iso H.graph) : i = StableGraphCode.Iso.refl H.graph := by
  have vertex (v) : i.vertexEquiv v = v := by
    rcases anchors v with ⟨s, rfl⟩ | ⟨pos, others⟩
    · exact i.legVertex_comm s
    · by_contra other
      exact pos.ne' ((i.genus_comm v).symm.trans (others _ other))
  have edge (j) : i.edgeEquiv j = j := (one _).trans (one j).symm
  apply StableGraphCode.Iso.ext (Equiv.ext vertex) (Equiv.ext edge)
  funext j
  apply Equiv.ext
  intro b
  rw [one j]
  change i.branchEquiv t.1 b = b
  apply branches _ _ sep
  simpa only [vertex, edge] using (i.endpoint_comm t.1 b).symm

/-- The raw self-refinement has exactly the two negative flag insertions,
each occurring once. All original cotangent and kappa decorations are retained. -/
theorem rawBasis_self (H : DecoratedStableGraph S) (t : Flag H) (one : ∀ j, j = t.1)
    (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H) :
    let B := boundary H t one
    GiventalRefinementPacket.rawBasis (TautologicalStratum.mk H rfl) B =
      GiventalSharedEdgeExpansion.signedExcess (H := H) B (StableGraphCode.Iso.refl _) t := by
  classical
  let B := boundary H t one
  letI := StableGraphCode.isoFintype H.graph H.graph
  let idIso := StableGraphCode.Iso.refl H.graph
  change (H.automorphismCount : ℚ) • expansion H B = _
  refine (congrArg ((H.automorphismCount : ℚ) • ·)
    (expansion_eq_numbered H t one sep anchors)).trans ?_
  refine (GiventalSharedEdgeExpansion.raw_numbered_eq_sum (H := H) B
    (lt_of_le_of_lt (Nat.zero_le _) t.1.isLt)).trans ?_
  apply Finset.sum_eq_single idIso
  · exact fun i _ h ↦ (h (iso_eq_refl t one sep anchors i)).elim
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

open GiventalRefinementDecoration GiventalRefinementTerms GiventalSharedEdgeExpansion in
open Classical in
/-- In the original graph numbering the two surviving coordinates are obtained
by incrementing one flag power. Every other exponent vector has coefficient zero. -/
theorem rawBasis_self_coefficient (H : DecoratedStableGraph S) (t : Flag H) (one : ∀ j, j = t.1)
    (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H)
    (u : Symbol H →₀ ℕ) :
    GiventalRefinementPacket.rawBasis (TautologicalStratum.mk H rfl) (boundary H t one)
      (term (bare H.graph) t u) =
      -((if indices H + Finsupp.single (.flag t) 1 = u then 1 else 0) +
        (if indices H + Finsupp.single (.flag (mate t)) 1 = u then 1 else 0)) := by
  classical
  let B := boundary H t one
  have ex : exponents (H := H) B (StableGraphCode.Iso.refl _) = indices H := by
    have ident : symbol (bareIso (StableGraphCode.Iso.refl H.graph)) = id := by
      funext a
      cases a <;> rfl
    change Finsupp.mapDomain (symbol (bareIso (StableGraphCode.Iso.refl H.graph))) (indices H) = _
    rw [ident, Finsupp.mapDomain_id]
  have inj : Function.Injective (term (bare H.graph) t) :=
    GiventalCorollaGeometricExpansion.term_injective B
  rw [rawBasis_self H t one sep anchors]
  change (signedExcess (H := H) B (StableGraphCode.Iso.refl _) t) _ = _
  simp only [signedExcess, ex, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.single_apply]
  dsimp only [B, boundary]
  simp only [inj.eq_iff]
  rfl

end AxiomaticGW.GKM.GiventalCoincidentSplit

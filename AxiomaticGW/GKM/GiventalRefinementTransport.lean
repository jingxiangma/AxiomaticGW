/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementOrbits

/-!
# Transport of common refinements between isomorphic presentations

An isomorphism can change the numbered incidence table, the ordering of the two
branches at each edge, and the decorations attached to the numbered vertices. Both
the connected input contraction and the prescribed ordered boundary survive transport.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementTransport
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalContractionOrbits GiventalBoundaryType GiventalRefinementDecoration
open GiventalRefinementTerms GiventalRefinementOrbits
variable {S : Type} [Fintype S] {G H K L : DecoratedStableGraph S}

/-- Transport the flag on an edge using its own branch equivalence. -/
def flags (a : G.Iso K) : Flag G ≃ Flag K :=
  (Equiv.prodCongrRight a.graphIso.branchEquiv).trans
    (a.graphIso.edgeEquiv.prodCongr (Equiv.refl _))

theorem flags_mate (a : G.Iso K) (t : Flag G) : mate (flags a t) = flags a (mate t) := by
  have perm : ∀ (σ : Equiv.Perm (Fin 2)) (b : Fin 2),
      Equiv.swap 0 1 (σ b) = σ (Equiv.swap 0 1 b) := by decide +kernel
  exact Prod.ext rfl (perm (a.graphIso.branchEquiv t.1) t.2)

theorem flags_symm (a : G.Iso K) : flags a.symm = (flags a).symm :=
  Equiv.ext (fun _ ↦ rfl)

/-- Transfer the input embedding and the ordered boundary flag simultaneously. -/
def transport (a : G.Iso K) (b : H.Iso L) (m : Maps G H) : Maps K L where
  boundary := flags a m.boundary
  input := ((flags b).symm.toEmbedding.trans m.input).trans (flags a).toEmbedding
  paired t := by
    change flags a (m.input ((flags b).symm (mate t))) = mate (flags a (m.input _))
    rw [← flags_symm, ← flags_mate, m.paired, flags_mate]
    rfl
  cover j := by
    obtain ⟨k, rfl⟩ := a.graphIso.edgeEquiv.surjective j
    rcases m.cover k with h | ⟨t, h⟩
    · exact Or.inl (congrArg a.graphIso.edgeEquiv h)
    · refine Or.inr ⟨flags b t, ?_⟩
      change a.graphIso.edgeEquiv (m.input ((flags b).symm (flags b t))).1 = _
      rw [Equiv.symm_apply_apply, h]

theorem transport_inv (a : G.Iso K) (b : H.Iso L) (m : Maps G H) :
    transport a.symm b.symm (transport a b m) = m := by
  apply Maps.ext
  · exact (flags a).symm_apply_apply _
  · ext t : 1
    change flags a.symm (flags a (m.input ((flags b).symm ((flags b.symm).symm t)))) = _
    rw [flags_symm, flags_symm, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Equivalence of all numbered refinements, including those subsequently filtered out. -/
def transports (a : G.Iso K) (b : H.Iso L) : Maps G H ≃ Maps K L where
  toFun := transport a b
  invFun := transport a.symm b.symm
  left_inv := transport_inv a b
  right_inv m := by
    apply Maps.ext
    · exact (flags a).apply_symm_apply _
    · ext t : 1
      change flags a (flags a.symm (m.input ((flags b.symm).symm ((flags b).symm t)))) = _
      rw [flags_symm, flags_symm, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem input_transport (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (t : Flag H) :
    (transport a b m).input (flags b t) = flags a (m.input t) := by
  change flags a (m.input ((flags b).symm (flags b t))) = _
  rw [Equiv.symm_apply_apply]

theorem endpoint_transport (a : G.Iso K) (t : Flag G) :
    atFlag K (flags a t) = a.graphIso.vertexEquiv (atFlag G t) :=
  (a.graphIso.endpoint_comm t.1 t.2).symm

theorem retained (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (j) :
    a.graphIso.edgeEquiv j ∈ Set.range (transport a b m).inputEdges ↔
      j ∈ Set.range m.inputEdges := by
  let t : Flag G := (j, 0)
  change (flags a t).1 ∈ Set.range (transport a b m).inputEdges ↔ t.1 ∈ Set.range m.inputEdges
  rw [← in_range_input, ← in_range_input]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨i, rfl⟩ := (flags b).surjective u
    exact ⟨i, (flags a).injective ((input_transport a b m i).symm.trans hu)⟩
  · rintro ⟨i, hi⟩
    exact ⟨flags b i, (input_transport a b m i).trans (congrArg (flags a) hi)⟩

private theorem atBoundary_iff (m : Maps G H) (v : Vertex G) :
    AtBoundary m v ↔ ∃ i : Fin 2, v = G.graph.endpoint m.boundary.1 i := by
  constructor
  · exact fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem atBoundary_transport (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (v : Vertex G) :
    AtBoundary (transport a b m) (a.graphIso.vertexEquiv v) ↔ AtBoundary m v := by
  rw [atBoundary_iff, atBoundary_iff]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := (a.graphIso.branchEquiv m.boundary.1).surjective j
    exact ⟨i, a.graphIso.vertexEquiv.injective
      (hj.trans (a.graphIso.endpoint_comm m.boundary.1 i).symm)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨a.graphIso.branchEquiv _ i, a.graphIso.endpoint_comm _ i⟩

theorem fiber_transport (a : G.Iso K) (b : H.Iso L) (m : Maps G H)
    (v w : Vertex G) :
    Fiber (transport a b m) (a.graphIso.vertexEquiv v) (a.graphIso.vertexEquiv w) ↔
      Fiber m v w := by
  rw [fiber_iff, fiber_iff, a.graphIso.vertexEquiv.injective.eq_iff,
    atBoundary_transport, atBoundary_transport]
  change (_ = _ ∨ a.graphIso.edgeEquiv m.boundary.1 ∉
    Set.range (transport a b m).inputEdges ∧ _) ↔ _
  rw [retained]

/-- Transport the contraction on vertices using the actual vertex permutations of both graphs. -/
def vertexMapIso (a : G.Iso K) (b : H.Iso L) {m : Maps G H} (f : VertexMap m) :
    VertexMap (transport a b m) where
  toFun v := b.graphIso.vertexEquiv (f.toFun (a.graphIso.vertexEquiv.symm v))
  incident := by
    intro u
    obtain ⟨i, rfl⟩ := (flags b).surjective u
    rw [input_transport, endpoint_transport, Equiv.symm_apply_apply, f.incident, endpoint_transport]
  same := by
    intro v w
    obtain ⟨v, rfl⟩ := a.graphIso.vertexEquiv.surjective v
    obtain ⟨w, rfl⟩ := a.graphIso.vertexEquiv.surjective w
    rw [fiber_transport, f.same, b.graphIso.vertexEquiv.injective.eq_iff,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  onto := b.graphIso.vertexEquiv.surjective.comp
    (f.onto.comp a.graphIso.vertexEquiv.symm.surjective)

theorem vertex_apply (a : G.Iso K) (b : H.Iso L) {m : Maps G H} (f : VertexMap m) (v : Vertex G) :
    (vertexMapIso a b f).toFun (a.graphIso.vertexEquiv v) =
      b.graphIso.vertexEquiv (f.toFun v) := by
  dsimp only [vertexMapIso]
  rw [Equiv.symm_apply_apply]

theorem vertex_fibre (a : G.Iso K) (b : H.Iso L) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (vertexMapIso a b f).verticesOver (b.graphIso.vertexEquiv w) =
      (f.verticesOver w).map a.graphIso.vertexEquiv.toEmbedding := by
  ext x
  obtain ⟨v, rfl⟩ := a.graphIso.vertexEquiv.surjective x
  rw [VertexMap.mem_verticesOver, vertex_apply, b.graphIso.vertexEquiv.injective.eq_iff]
  change _ ↔ a.graphIso.vertexEquiv.toEmbedding v ∈ _
  rw [Finset.mem_map', VertexMap.mem_verticesOver]

theorem edge_fibre (a : G.Iso K) (b : H.Iso L) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (vertexMapIso a b f).edgesOver (b.graphIso.vertexEquiv w) =
      (f.edgesOver w).map a.graphIso.edgeEquiv.toEmbedding := by
  ext x
  obtain ⟨j, rfl⟩ := a.graphIso.edgeEquiv.surjective x
  change _ ↔ a.graphIso.edgeEquiv.toEmbedding j ∈ _
  rw [Finset.mem_map', VertexMap.mem_edgesOver, VertexMap.mem_edgesOver, retained]
  apply and_congr_right
  intro hj
  let k := (a.graphIso.branchEquiv j).symm 0
  have he : a.graphIso.vertexEquiv (G.graph.endpoint j k) =
      K.graph.endpoint (a.graphIso.edgeEquiv j) 0 := by
    rw [a.graphIso.endpoint_comm, Equiv.apply_symm_apply]
  rw [← he, vertex_apply, omitted_endpoint m f j hj k, b.graphIso.vertexEquiv.injective.eq_iff]

theorem genus_fibre (a : G.Iso K) (b : H.Iso L) {m : Maps G H} (f : VertexMap m) (w : Vertex H) :
    (vertexMapIso a b f).arithmeticGenus (b.graphIso.vertexEquiv w) = f.arithmeticGenus w := by
  simp only [VertexMap.arithmeticGenus, vertex_fibre, edge_fibre, Finset.card_map,
    Finset.sum_map, Equiv.coe_toEmbedding, a.graphIso.genus_comm]

private theorem contracts_forward (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (hm : ContractsTo m) :
    ContractsTo (transport a b m) := by
  obtain ⟨f, hleg, hgen⟩ := hm
  refine ⟨vertexMapIso a b f, fun s ↦ ?_, fun u ↦ ?_⟩
  · rw [← a.graphIso.legVertex_comm s, vertex_apply, hleg, b.graphIso.legVertex_comm]
  · obtain ⟨w, rfl⟩ := b.graphIso.vertexEquiv.surjective u
    rw [genus_fibre, hgen, b.graphIso.genus_comm]

theorem contracts (a : G.Iso K) (b : H.Iso L) (m : Maps G H) :
    ContractsTo (transport a b m) ↔ ContractsTo m := by
  refine ⟨fun h ↦ ?_, contracts_forward a b m⟩
  simpa only [transport_inv] using contracts_forward a.symm b.symm _ h

section Boundary
variable (B : OrderedBoundary S)

private theorem path_renumber (a : G.Iso K) (e : Fin G.graph.edgeCount) (v w) :
    K.graph.AwayPath (a.graphIso.edgeEquiv e) (a.graphIso.vertexEquiv v)
      (a.graphIso.vertexEquiv w) ↔
      G.graph.AwayPath e v w := by
  refine ⟨fun h ↦ ?_, a.graphIso.awayPath_map e⟩
  simpa only [StableGraphCode.Iso.symm, Equiv.symm_apply_apply] using
    a.graphIso.symm.awayPath_map (a.graphIso.edgeEquiv e) h

private theorem same_ends {t : Flag G} (f : B.Contraction t) (j : Fin G.graph.edgeCount)
    (hj : j ≠ t.1) (i : Fin 2) : f.vertex (G.graph.endpoint j i) =
      f.vertex (G.graph.endpoint j 0) := by
  fin_cases i
  · rfl
  · exact (f.same _ _).mp (.single ⟨⟨j, hj⟩, Or.inr ⟨rfl, rfl⟩⟩)

private theorem genus_renumber {t : Flag G} (f : B.Contraction t) (a : G.Iso K) (w : B.Vertex) :
    B.genusOver (flags a t) (f.vertex ∘ a.graphIso.vertexEquiv.symm) w =
      B.genusOver t f.vertex w := by
  let v := a.graphIso.vertexEquiv
  let e := a.graphIso.edgeEquiv
  have hv : Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w) =
      (Finset.univ.filter (fun x ↦ f.vertex x = w)).map v.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := v.surjective x
    change _ ↔ v.toEmbedding y ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  have he : Finset.univ.filter (fun j ↦ j ≠ e t.1 ∧ f.vertex (v.symm (K.graph.endpoint j 0)) = w) =
      (Finset.univ.filter (fun j ↦ j ≠ t.1 ∧ f.vertex (G.graph.endpoint j 0) = w)).map
        e.toEmbedding := by
    ext x
    obtain ⟨j, rfl⟩ := e.surjective x
    change _ ↔ e.toEmbedding j ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e.injective.eq_iff]
    apply and_congr_right
    intro hj
    let b := (a.graphIso.branchEquiv j).symm 0
    have h : v (G.graph.endpoint j b) = K.graph.endpoint (e j) 0 := by
      rw [show v (G.graph.endpoint j b) = _ from a.graphIso.endpoint_comm j b,
        Equiv.apply_symm_apply]
    rw [← h, v.symm_apply_apply, same_ends B f j hj b]
  change (∑ x ∈ Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w), K.graph.genus x) +
    ((Finset.univ.filter (fun j ↦ j ≠ e t.1 ∧ f.vertex (v.symm (K.graph.endpoint j 0)) = w)).card +
      1 - (Finset.univ.filter (fun x ↦ f.vertex (v.symm x) = w)).card) = _
  rw [hv, he, Finset.card_map, Finset.card_map, Finset.sum_map]
  simp only [v, Equiv.coe_toEmbedding, a.graphIso.genus_comm, OrderedBoundary.genusOver]

private theorem boundary_forward (b : G.Iso K) (u : Flag G) (f : B.Contraction u) :
      Nonempty (B.Contraction (flags b u)) := by
  refine ⟨{ vertex := f.vertex ∘ b.graphIso.vertexEquiv.symm
            onto := f.onto.comp b.graphIso.vertexEquiv.symm.surjective
            same := ?_, first := ?_, second := ?_, markings := ?_, genera := ?_ }⟩
  · intro x y
    obtain ⟨i, rfl⟩ := b.graphIso.vertexEquiv.surjective x
    obtain ⟨j, rfl⟩ := b.graphIso.vertexEquiv.surjective y
    exact (path_renumber b u.1 i j).trans <| by
        simp only [Function.comp_apply, Equiv.symm_apply_apply, f.same]
  · rw [endpoint_transport, Function.comp_apply, Equiv.symm_apply_apply,
        f.first]
  · rw [flags_mate, endpoint_transport, Function.comp_apply,
        Equiv.symm_apply_apply, f.second]
  · intro s
    rw [← b.graphIso.legVertex_comm s, Function.comp_apply, Equiv.symm_apply_apply, f.markings]
  · exact fun w ↦ (genus_renumber B f b w).trans (f.genera w)

/-- The ordered one-edge target has identical eligible maps on either presentation. -/
theorem boundary_eligible (a : G.Iso K) (t : Flag G) :
    Nonempty (B.Contraction (flags a t)) ↔ Nonempty (B.Contraction t) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ boundary_forward B a t f⟩
  simpa only [flags_symm, Equiv.symm_apply_apply] using boundary_forward B a.symm (flags a t) f

end Boundary

/-- The external labels are fixed, and old branch indices and kappa fibres follow the
edge and vertex equivalences of the actual presentation isomorphism. -/
def symbol (a : G.Iso K) : Symbol G → Symbol K
  | .leg s => .leg s
  | .flag t => .flag (flags a t)
  | .kappa v i => .kappa (a.graphIso.vertexEquiv v) i

theorem symbol_injective (a : G.Iso K) : Function.Injective (symbol a) := by
  have inv (z : Symbol G) : symbol a.symm (symbol a z) = z := by
    cases z with
    | leg s => rfl
    | flag t => exact congrArg Variable.flag ((flags a).symm_apply_apply t)
    | kappa v i =>
      exact congrArg (fun w ↦ Variable.kappa w i) (a.graphIso.vertexEquiv.symm_apply_apply v)
  exact Function.LeftInverse.injective inv

theorem term_iso (a : G.Iso K) (t : Flag G) (u : Symbol G →₀ ℕ) :
    term K (flags a t) (u.mapDomain (symbol a)) = term G t u := by
  symm
  apply Quotient.sound
  have keep (z : Symbol G) : u.mapDomain (symbol a) (symbol a z) = u z :=
    Finsupp.mapDomain_apply (symbol_injective a) _ _
  exact ⟨{ graphIso := a.graphIso
           legPsiPower_comm := fun s ↦ keep (.leg s)
           kappaPower_comm := fun v i ↦ keep (.kappa v i)
           halfEdgePsiPower_comm := fun j b ↦ keep (.flag (j, b)) }, rfl⟩

variable {A : Type*} [CommRing A]
private theorem monomial_iso (a : H.Iso L) (x : Symbol H → A) (y : Symbol L → A)
    (hy : ∀ s, y (symbol a s) = x s) : monomial L y = monomial H x := by
  unfold monomial
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun s _ ↦ by
        rw [a.legPsiPower_comm]
        exact congrArg (· ^ _) (hy (.leg s))
    · symm
      apply Fintype.prod_equiv (flags a)
      intro t
      change x (.flag t) ^ H.halfEdgePsiPower t.1 t.2 =
        y (.flag (flags a t)) ^ L.halfEdgePsiPower (a.graphIso.edgeEquiv t.1)
          (a.graphIso.branchEquiv t.1 t.2)
      rw [a.halfEdgePsiPower_comm, ← hy (.flag t)]
      rfl
  · symm
    apply Fintype.prod_equiv a.graphIso.vertexEquiv
    intro v
    have h : L.kappaPower (a.graphIso.vertexEquiv v) = H.kappaPower v :=
      Finsupp.ext (a.kappaPower_comm v)
    rw [h]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (· ^ _) (hy (.kappa v i)).symm

theorem generator_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (f : VertexMap m)
    (x : Symbol G → A) (y : Symbol K → A) (h : ∀ z, y (symbol a z) = x z) (z : Symbol H) :
    generator (transport a b m) (vertexMapIso a b f) y (symbol b z) = generator m f x z := by
  cases z with
  | leg s => exact h (.leg s)
  | flag t =>
    change y (.flag ((transport a b m).input (flags b t))) = x (.flag (m.input t))
    rw [input_transport]
    exact h (.flag _)
  | kappa v i =>
    change (∑ u ∈ (vertexMapIso a b f).verticesOver (b.graphIso.vertexEquiv v),
      y (.kappa u i)) = _
    rw [vertex_fibre, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ h (.kappa u i)

theorem excess_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H)
    (x : Symbol G → A) (y : Symbol K → A) (h : ∀ z, y (symbol a z) = x z) :
    excess (transport a b m) y = excess m x := by
  classical
  unfold excess
  by_cases he : m.boundary.1 ∈ Set.range m.inputEdges
  · have h' : (transport a b m).boundary.1 ∈ Set.range (transport a b m).inputEdges :=
      (retained a b m _).mpr he
    rw [if_pos h', if_pos he]
    change -(y (.flag (flags a m.boundary)) + y (.flag (mate (flags a m.boundary)))) = _
    rw [flags_mate, show y (.flag (flags a m.boundary)) = _ from h (.flag m.boundary),
      show y (.flag (flags a (mate m.boundary))) = _ from h (.flag (mate m.boundary))]
  · have h' : (transport a b m).boundary.1 ∉ Set.range (transport a b m).inputEdges :=
      mt (retained a b m _).mp he
    rw [if_neg h', if_neg he]

/-- The full transferred value is independent of both graph numberings whenever the
evaluation on the refinement is transported by its decorated graph isomorphism. -/
theorem transfer_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (f : VertexMap m)
    (x : Symbol G → A) (y : Symbol K → A) (h : ∀ z, y (symbol a z) = x z) :
    transfer (transport a b m) (vertexMapIso a b f) y = transfer m f x := by
  unfold transfer
  rw [excess_iso a b m x y h, monomial_iso b _ _ (generator_iso a b m f x y h)]

/-- The polynomial on another numbering is the literal variable renaming of the original. -/
theorem polynomial_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (f : VertexMap m) :
    polynomial (transport a b m) (vertexMapIso a b f) =
      MvPolynomial.rename (symbol a) (polynomial m f) := by
  let P := MvPolynomial (Symbol K) ℚ
  let x (z : Symbol G) : P := MvPolynomial.X (symbol a z)
  have h := transfer_iso a b m f x (MvPolynomial.X : Symbol K → P) (fun _ ↦ rfl)
  have k := map_transfer (A := MvPolynomial (Symbol G) ℚ) (E := P)
    (MvPolynomial.rename (R := ℚ) (symbol a)).toRingHom
    m f MvPolynomial.X
  rw [polynomial, polynomial, h]
  apply Eq.trans _ k.symm
  apply congrArg (transfer m f)
  funext v
  exact (MvPolynomial.rename_X (symbol a) v).symm

theorem collect_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H) (f : VertexMap m) :
    collect (transport a b m) (vertexMapIso a b f) = collect m f := by
  classical
  have h := symbol_injective a
  simp only [collect, polynomial_iso a b m f]
  rw [MvPolynomial.support_rename_of_injective h,
    Finset.sum_image (Finsupp.mapDomain_injective h).injOn]
  apply Finset.sum_congr rfl
  intro u _
  rw [MvPolynomial.coeff_rename_mapDomain _ h]
  exact congrArg (fun k ↦ Finsupp.single k _) (term_iso a _ _)

theorem contribution_iso (a : G.Iso K) (b : H.Iso L) (m : Maps G H) :
    markedContribution (transport a b m) = markedContribution m := by
  classical
  by_cases h : Nonempty (VertexMap m)
  · rw [markedContribution_eq _ (vertexMapIso a b h.some), markedContribution_eq _ h.some]
    exact collect_iso a b m h.some
  · have hn : ¬ Nonempty (VertexMap (transport a b m)) := by
      rintro ⟨f⟩
      have hh : Nonempty (VertexMap (transport a.symm b.symm (transport a b m))) :=
        ⟨vertexMapIso a.symm b.symm f⟩
      exact h (by simpa only [transport_inv] using hh)
    simp only [markedContribution, dif_neg hn, dif_neg h]

open Classical in
/-- The normalized numbered sum on one underlying incidence graph. -/
def numbered (G H : DecoratedStableGraph S) (B : OrderedBoundary S) : MarkedClass S →₀ ℚ :=
  ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
    ∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
      markedContribution m

/-- This complete contribution is independent of which incidence and input
presentations are chosen, including the two stabilizer normalizations. -/
theorem numbered_iso (a : G.Iso K) (b : H.Iso L) (B : OrderedBoundary S) :
    numbered G H B = numbered K L B := by
  classical
  simp only [numbered, a.automorphismCount_eq, b.automorphismCount_eq, Finset.sum_filter]
  apply congrArg (_ • ·)
  apply Fintype.sum_equiv (transports a b)
  intro m
  change _ = if ContractsTo (transport a b m) ∧ Nonempty (B.Contraction (flags a m.boundary))
    then markedContribution (transport a b m) else 0
  rw [contracts, boundary_eligible, contribution_iso]

end AxiomaticGW.GKM.GiventalRefinementTransport

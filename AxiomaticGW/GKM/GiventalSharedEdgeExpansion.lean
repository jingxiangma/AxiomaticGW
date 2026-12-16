/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaMultiplicity
public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # The self-intersection contribution of a labelled boundary graph

An identification of the input incidence with the ordered boundary carries every
decoration to the normalization. The retained node contributes minus the sum of
the cotangents at its two flags.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalSharedEdgeExpansion
open GiventalBoundaryLifts GiventalNodeOrbits GiventalBoundaryType GiventalBoundaryContraction
open GiventalRefinementDecoration GiventalRefinementTerms GiventalRefinementOrbits
open GiventalRefinementTransport GiventalRefinementEnumeration GiventalCorollaRefinement
open GiventalCorollaMultiplicity GiventalRefinementPacket

variable {S : Type} [Fintype S] (B : OrderedBoundary S) {H : DecoratedStableGraph S}

/-- A shared-node lift whose input flag map is the specified incidence identification. -/
def liftIso (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) : Maps (bare B.graph) H where
  boundary := t
  input := (flags (bareIso i)).toEmbedding
  paired u := (flags_mate (bareIso i) u).symm
  cover j := Or.inl ((B.only j).trans (B.only t.1).symm)

private theorem shared (m : Maps (bare B.graph) H) (j : Fin H.graph.edgeCount) :
    m.boundary.1 ∈ Set.range m.inputEdges :=
  ⟨j, (B.only _).trans (B.only _).symm⟩

/-- The vertex contraction of an incidence identification is its inverse bijection. -/
def fibre (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) : VertexMap (liftIso B i t) where
  toFun := i.vertexEquiv.symm
  incident u := i.vertexEquiv.symm_apply_eq.mpr (i.endpoint_comm u.1 u.2).symm
  same v w := by
    rw [fiber_iff, i.vertexEquiv.symm.injective.eq_iff]
    exact or_iff_left_of_imp (fun h ↦ (h.1 (shared B _ (i.edgeEquiv.symm B.edge))).elim)
  onto := i.vertexEquiv.symm.surjective

theorem verticesOver (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) (w : Vertex H) :
    (fibre B i t).verticesOver w = {i.vertexEquiv w} := by
  ext v
  exact (VertexMap.mem_verticesOver _ _ _).trans
    (i.vertexEquiv.symm_apply_eq.trans Finset.mem_singleton.symm)

theorem contracts (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) :
    ContractsTo (liftIso B i t) := by
  refine ⟨fibre B i t, fun s ↦ i.vertexEquiv.symm_apply_eq.mpr (i.legVertex_comm s).symm, ?_⟩
  intro w
  rw [VertexMap.arithmeticGenus_eq, if_neg (fun h ↦ h.1 (shared B _ (i.edgeEquiv.symm B.edge))),
    verticesOver]
  change (∑ v ∈ ({i.vertexEquiv w} : Finset (Fin B.graph.vertexCount)), B.graph.genus v) + 0 = _
  rw [Finset.sum_singleton, Nat.add_zero]
  exact i.genus_comm w

private theorem recover (m : Maps (bare B.graph) H) (hm : ContractsTo m)
    (he : m.boundary.1 ∈ Set.range m.inputEdges) :
    liftIso B (sharedGraphIso m hm he) m.boundary = m := by
  apply Maps.ext (by rfl : (liftIso B (sharedGraphIso m hm he) m.boundary).boundary = m.boundary)
  ext u : 1
  exact Prod.ext (m.input_edge u).symm rfl

private theorem lift_injective (t : Flag (bare B.graph)) :
    Function.Injective (fun i : H.graph.Iso B.graph ↦ liftIso B i t) := by
  intro i k h
  have flags_eq (u : Flag H) := congrArg (fun m : Maps (bare B.graph) H ↦ m.input u) h
  have he (j) : i.edgeEquiv j = k.edgeEquiv j := congrArg Prod.fst (flags_eq (j, 0))
  have hb (j) (b) : i.branchEquiv j b = k.branchEquiv j b := congrArg Prod.snd (flags_eq (j, b))
  apply StableGraphCode.Iso.ext _ (Equiv.ext he) (funext (fun j ↦ Equiv.ext (hb j)))
  apply Equiv.ext
  intro v
  obtain ⟨u, hv⟩ := exists_flag_at (H := H) (i.edgeEquiv.symm B.edge, 0) v
  rw [← hv]
  exact (i.endpoint_comm ..).trans ((congrArg₂ B.graph.endpoint (he _) (hb _ _)).trans
    (k.endpoint_comm ..).symm)

/-- Submitted cotangent and kappa exponents after a bare incidence identification. -/
def exponents (i : H.graph.Iso B.graph) : Symbol (bare B.graph) →₀ ℕ :=
  (indices H).mapDomain (symbol (bareIso i))

/-- Transport the full input graph onto the prescribed incidence numbering.
The new leg, flag and vertex powers are precisely the submitted exponents. -/
def decorationIso (D : DecoratedStableGraph S) (i : D.graph.Iso B.graph) :
    D.Iso (decorate (bare B.graph) (exponents B i)) :=
  let keep (z : Symbol D) : exponents B i (symbol (bareIso i) z) = indices D z :=
    Finsupp.mapDomain_apply (symbol_injective (bareIso i)) (indices D) z
  { graphIso := i
    legPsiPower_comm := fun s ↦ (keep (.leg s)).trans (indices_leg D s)
    halfEdgePsiPower_comm := fun j b ↦ (keep (.flag (j, b))).trans (indices_flag D _)
    kappaPower_comm := fun v j ↦ (keep (.kappa v j)).trans (indices_kappa D v j) }

/-- The signed excess at the retained edge. Coincident marked classes accumulate
their two coefficients in the finitely supported sum. -/
def signedExcess (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) : MarkedClass S →₀ ℚ :=
  -(Finsupp.single (term (bare B.graph) t (exponents B i + Finsupp.single (.flag t) 1)) 1 +
    Finsupp.single (term (bare B.graph) t
      (exponents B i + Finsupp.single (.flag (mate t)) 1)) 1)

theorem collect_liftIso (i : H.graph.Iso B.graph) (t : Flag (bare B.graph)) :
    collect (liftIso B i t) (fibre B i t) = signedExcess B i t := by
  classical
  let G := bare B.graph
  let σ : Symbol H → Symbol G := symbol (G := bare H.graph) (K := bare B.graph) (bareIso i)
  have gen (z : Symbol H) : generator (liftIso B i t) (fibre B i t)
      (MvPolynomial.X : Symbol G → MvPolynomial (Symbol G) ℚ) z = MvPolynomial.X (σ z) := by
    cases z with
    | leg _ => rfl
    | flag _ => rfl
    | kappa v j =>
      change ∑ x ∈ (fibre B i t).verticesOver v, MvPolynomial.X (.kappa x j : Symbol G) = _
      rw [verticesOver]
      change ∑ x ∈ ({i.vertexEquiv v} : Finset (Fin B.graph.vertexCount)), _ = _
      exact Finset.sum_singleton _ _
  have hm := congrArg (MvPolynomial.rename (R := ℚ) σ) (monomial_X H)
  simp only [monomial, Finsupp.prod, map_mul, map_prod, map_pow, MvPolynomial.rename_X,
    MvPolynomial.rename_monomial] at hm
  let poly := polynomial (liftIso B i t) (fibre B i t)
  have hp : poly = -(MvPolynomial.monomial (exponents B i + Finsupp.single (.flag t) 1) 1 +
      MvPolynomial.monomial (exponents B i + Finsupp.single (.flag (mate t)) 1) 1) := by
    unfold poly polynomial transfer excess
    rw [if_pos (shared B _ (i.edgeEquiv.symm B.edge))]
    simp only [monomial, gen, Finsupp.prod]
    rw [hm, mul_neg, mul_add]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, exponents, σ, liftIso]
    rfl
  change Finsupp.mapDomain.addMonoidHom (term G t) (AddMonoidAlgebra.coeff poly) = _
  rw [hp, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add, map_neg, map_add]
  exact congrArg Neg.neg (congrArg₂ (· + ·) Finsupp.mapDomain_single Finsupp.mapDomain_single)


attribute [local instance] StableGraphCode.isoFintype

/-- For a nodal input the raw contribution of the boundary's own incidence is
the signed excess summed over all label- and genus-preserving identifications.
Only genuine identifications, including any permitted branch exchanges, occur. -/
theorem raw_numbered_eq_sum (hH : 0 < H.graph.edgeCount) :
    (H.automorphismCount : ℚ) • numbered (bare B.graph) H B =
      ∑ i : H.graph.Iso B.graph, signedExcess B i (B.edge, B.first) := by
  classical
  let G := bare B.graph
  let t : Flag G := (B.edge, B.first)
  let good := Finset.univ.filter (fun m : Maps G H ↦
    ContractsTo m ∧ Nonempty (B.Contraction m.boundary))
  let orbit (p : Aut G × H.graph.Iso B.graph) : ↥good :=
    ⟨(p.1, (1 : Aut H)) • liftIso B p.2 t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (GiventalContractionOrbits.contractsTo_smul _ _).mpr (contracts B _ _),
      (B.eligible_smul _ _).mpr ⟨identityContraction B⟩⟩⟩
  have inj : Function.Injective orbit := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain rfl : a = b := aut_flag_injective B t (congrArg (fun z : ↥good ↦ z.val.boundary) h)
    have hmap := congrArg Subtype.val h
    change (a, (1 : Aut H)) • liftIso B i t = (a, (1 : Aut H)) • liftIso B j t at hmap
    exact Prod.ext rfl (lift_injective B t (MulAction.injective _ hmap))
  have surj : Function.Surjective orbit := by
    rintro ⟨m, hm⟩
    obtain ⟨hc, ⟨b⟩⟩ := (Finset.mem_filter.mp hm).2
    let a : Aut G := bareIso (orderedIso (G := G) b (fun j ↦ (B.only j).trans (B.only _).symm))
    let k := (a, (1 : Aut H)) • m
    have ht : k.boundary = t := Prod.ext rfl (Equiv.swap_apply_left _ _)
    have hck : ContractsTo k := (GiventalContractionOrbits.contractsTo_smul _ _).mpr hc
    let i := sharedGraphIso k hck (shared B k ⟨0, hH⟩)
    have hi : liftIso B i t = k := ht ▸ recover B k hck (shared B k ⟨0, hH⟩)
    refine ⟨(a⁻¹, i), Subtype.ext ?_⟩
    change (a⁻¹, (1 : Aut H)) • liftIso B i t = m
    rw [hi]
    exact inv_smul_smul (a, (1 : Aut H)) m
  let e := Equiv.ofBijective orbit ⟨inj, surj⟩
  have hsum : (∑ m ∈ good, markedContribution m) =
      ∑ p : Aut G × H.graph.Iso B.graph, signedExcess B p.2 t := by
    rw [← Finset.sum_coe_sort]
    symm
    apply Fintype.sum_equiv e
    rintro ⟨a, i⟩
    change signedExcess B i t = markedContribution ((a, (1 : Aut H)) • liftIso B i t)
    rw [markedContribution_smul, markedContribution_eq _ (fibre B i t), collect_liftIso]
  rw [raw_numbered]
  change (G.automorphismCount : ℚ)⁻¹ • (∑ m ∈ good, markedContribution m) = _
  rw [hsum, Fintype.sum_prod_type]
  change (G.automorphismCount : ℚ)⁻¹ •
    (∑ _a : Aut G, ∑ i : H.graph.Iso B.graph, signedExcess B i t) = _
  rw [Finset.sum_const, Finset.card_univ,
    ← DecoratedStableGraph.automorphismCount_eq_card G, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne'), one_smul]

/-- With normalized input, divide the sum of signed identifications by the
automorphism order of the submitted decorated graph. -/
theorem numbered_eq_sum (hH : 0 < H.graph.edgeCount) :
    numbered (bare B.graph) H B = (H.automorphismCount : ℚ)⁻¹ •
      ∑ i : H.graph.Iso B.graph, signedExcess B i (B.edge, B.first) := by
  rw [← raw_numbered_eq_sum B hH, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'), one_smul]

/-- The full raw pullback of an arbitrary decorated divisor, separating the
self-intersection sum from the two-edge (transverse) common refinements.
If the label or genus partitions differ, the isomorphism sum is empty. -/
theorem rawBasis_eq_shared_add_transverse (hH : H.graph.edgeCount = 1)
    (hg : B.graph.totalGenus = H.graph.totalGenus) :
    rawBasis (TautologicalStratum.mk H rfl) B =
      (∑ i : H.graph.Iso B.graph, signedExcess B i (B.edge, B.first)) +
        (H.automorphismCount : ℚ) •
          ∑ x ∈ (candidates H).filter (fun x ↦ x.edgeCount = 2), coefficient x H B := by
  classical
  let target := TautologicalStratum.mk (bare B.graph) hg
  have ht : target ∈ candidates H := by
    apply Finset.mem_image.mpr
    refine ⟨target, ?_, rfl⟩
    apply TautologicalStratum.mk_mem_boundedStrata
    rw [bare_codimension, B.edgeCount, hH]
    decide
  have ht1 : target.edgeCount = 1 := B.edgeCount
  have incl : (candidates H).filter (fun x ↦ x.edgeCount = 2) ⊆ (candidates H).erase target := by
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e ↦ by subst x; omega, hx⟩
  have rest : ∑ x ∈ (candidates H).erase target, coefficient x H B =
      ∑ x ∈ (candidates H).filter (fun x ↦ x.edgeCount = 2), coefficient x H B := by
    symm
    apply Finset.sum_subset incl
    intro x hx hn
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    have hne2 (he : x.edgeCount = 2) := hn (Finset.mem_filter.mpr ⟨hx, he⟩)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    induction y using Quotient.inductionOn with
    | _ P =>
      change numbered (bare P.1.graph) H B = 0
      unfold numbered
      suffices (∑ m : Maps (bare P.1.graph) H
          with ContractsTo m ∧ Nonempty (B.Contraction m.boundary), markedContribution m) = 0 by
        rw [this, smul_zero]
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨_, ⟨b⟩⟩ := (Finset.mem_filter.mp hm).2
      have edges := m.edgeCount
      change P.1.graph.edgeCount = H.graph.edgeCount + _ at edges
      by_cases retained : m.boundary.1 ∈ Set.range m.inputEdges
      · rw [if_pos retained, hH] at edges
        have one (j : Fin P.1.graph.edgeCount) : j = m.boundary.1 := by
          apply Fin.ext
          have hj := j.isLt
          have hb : m.boundary.1.val < P.1.graph.edgeCount := m.boundary.1.isLt
          omega
        exact (hne (Quotient.sound ⟨bareIso (orderedIso (G := bare P.1.graph) b one)⟩)).elim
      · rw [if_neg retained, hH] at edges
        exact (hne2 edges).elim
  rw [rawBasis, onStratum_mk, expansion, ← Finset.add_sum_erase _ _ ht, rest, smul_add]
  change (H.automorphismCount : ℚ) • numbered (bare B.graph) H B + _ = _
  rw [raw_numbered_eq_sum B (by omega : 0 < H.graph.edgeCount)]
  rfl

end AxiomaticGW.GKM.GiventalSharedEdgeExpansion

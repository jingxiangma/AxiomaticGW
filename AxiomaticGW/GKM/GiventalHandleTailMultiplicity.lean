/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleRationalTailIso
public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Multiplicity of the rational tail along an ordered elliptic handle

Retaining the bridge fixes its two input branches. The two orientations of the
loop are related by the automorphism exchanging its flags, and the source
automorphism denominator cancels this orbit.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleTailMultiplicity

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryType GiventalBoundaryContraction
open GiventalRefinementOrbits GiventalRefinementTransport GiventalRefinementTerms
open GiventalHandleTransverse GiventalRefinementEnumeration GiventalRefinementPacket
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- The source automorphism action on the entire numbered lift is free:
the held and input flags together determine every edge image. -/
private theorem action_injective (m : Maps G H) :
    Function.Injective (fun a : Aut G ↦ (a, (1 : Aut H)) • m) := by
  intro a b h
  change (a, (1 : Aut H)) • m = (b, (1 : Aut H)) • m at h
  let k : Aut G × Aut H := (b, (1 : Aut H))⁻¹ * (a, (1 : Aut H))
  have hk : k ∈ MulAction.stabilizer (Aut G × Aut H) m := by
    change ((b, (1 : Aut H))⁻¹ * (a, (1 : Aut H))) • m = m
    rw [mul_smul, h, inv_smul_smul]
  have one : (⟨k,hk⟩ : MulAction.stabilizer (Aut G × Aut H) m) = 1 :=
    projection_injective m (by change (1 : Aut H)⁻¹ * 1 = 1; rw [inv_one, one_mul])
  exact (inv_mul_eq_one.mp (congrArg (fun x : MulAction.stabilizer (Aut G × Aut H) m ↦ x.val.1)
    one)).symm

private theorem numbered_of_orbit (B : OrderedBoundary S)
    (m : Maps G H) (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (orbit : ∀ n : Maps G H, ContractsTo n → B.Contraction n.boundary →
      ∃ a : Aut G, (a, (1 : Aut H)) • m = n) :
    (H.automorphismCount : ℚ) • numbered G H B =
      markedContribution m := by
  classical
  let good := Finset.univ.filter (fun n : Maps G H ↦
    ContractsTo n ∧ Nonempty (B.Contraction n.boundary))
  let f (a : Aut G) : ↥good :=
    ⟨(a, (1 : Aut H)) • m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (GiventalContractionOrbits.contractsTo_smul _ _).mpr hc, (B.eligible_smul _ _).mpr ⟨k⟩⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ action_injective m (congrArg Subtype.val h), ?_⟩
    rintro ⟨n,hn⟩
    obtain ⟨cn, ⟨kn⟩⟩ := (Finset.mem_filter.mp hn).2
    obtain ⟨a,ha⟩ := orbit n cn kn
    exact ⟨a,Subtype.ext ha⟩
  have sum : (∑ n ∈ good, markedContribution n) = ∑ _a : Aut G, markedContribution m := by
    rw [← Finset.sum_coe_sort]
    symm
    apply Fintype.sum_equiv (Equiv.ofBijective f bij)
    intro a
    exact (markedContribution_smul (a, (1 : Aut H)) m).symm
  rw [GiventalRefinementPacket.raw_numbered]
  change (G.automorphismCount : ℚ)⁻¹ • (∑ n ∈ good, markedContribution n) = _
  rw [sum, Finset.sum_const, Finset.card_univ, ← DecoratedStableGraph.automorphismCount_eq_card,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne'), one_smul]

open GiventalHandleRationalTail

private theorem equiv_refl_of_fix {n : ℕ} (hn : n = 2) (p : Equiv.Perm (Fin n))
    (j : Fin n) (h : p j = j) : p = Equiv.refl _ := by
  subst n
  exact (show ∀ (p : Equiv.Perm (Fin 2)) (j), p j = j → p = Equiv.refl _ by decide +kernel) p j h

variable {Γ Δ : StableGraphCode S} {m : Maps (bare Γ) (bare Δ)} {f : VertexMap m}

private def loopPerm (p : Profile m f) (σ : Equiv.Perm (Fin 2)) : Aut (bare Γ) :=
  bareIso {
    vertexEquiv := Equiv.refl _
    edgeEquiv := Equiv.refl _
    branchEquiv := fun j ↦ if j = m.boundary.1 then σ else Equiv.refl _
    legVertex_comm := fun _ ↦ rfl
    genus_comm := fun _ ↦ rfl
    endpoint_comm := by
      intro j b
      by_cases h : j = m.boundary.1
      · subst j
        exact (p.loop b).trans (p.loop _).symm
      · simp only [Equiv.refl_apply, if_neg h] }

/-- The only bare source symmetries independently exchange the two flags on the loop.
The rational tail cannot be exchanged with the vertex carrying the loop. -/
theorem automorphismCount (p : Profile m f) : (bare Γ).automorphismCount = 2 := by
  let G := bare Γ
  let e := m.boundary.1
  letI := DecoratedStableGraph.isoFintype G G
  let perm (a : G.Iso G) := a.graphIso.branchEquiv e
  have edge (a : G.Iso G) : a.graphIso.edgeEquiv = Equiv.refl _ := by
    apply equiv_refl_of_fix p.edges _ e
    rcases m.jointCover (a.graphIso.edgeEquiv e) with h | ⟨i,hi⟩
    · exact h
    · have same := congrArg a.graphIso.vertexEquiv ((p.loop 0).trans (p.loop 1).symm)
      rw [a.graphIso.endpoint_comm, a.graphIso.endpoint_comm] at same
      change m.inputEdges i = a.graphIso.edgeEquiv e at hi
      rw [← hi] at same
      have branches := (p.bridge i).injective same
      exact (Fin.zero_ne_one ((a.graphIso.branchEquiv e).injective branches)).elim
  have vertex (a : G.Iso G) : a.graphIso.vertexEquiv = Equiv.refl _ := by
    apply equiv_refl_of_fix p.vertices _ (atFlag G m.boundary)
    have h := a.graphIso.endpoint_comm e m.boundary.2
    rw [edge a] at h
    exact h.trans (p.loop _)
  let iso : G.Iso G ≃ Equiv.Perm (Fin 2) := {
    toFun := perm
    invFun := loopPerm p
    left_inv a := by
      apply DecoratedStableGraph.Iso.ext
      apply StableGraphCode.Iso.ext (vertex a).symm (edge a).symm
      funext j
      change (if j = e then perm a else Equiv.refl _) = a.graphIso.branchEquiv j
      rcases m.jointCover j with hj | ⟨i,rfl⟩
      · change j = e at hj
        subst j
        rw [if_pos rfl]
      · by_cases h : m.inputEdges i = e
        · rw [if_pos h, h]
        · rw [if_neg h]
          apply Equiv.ext
          intro b
          apply (p.bridge i).injective
          have h := a.graphIso.endpoint_comm (m.inputEdges i) b
          rw [edge a, vertex a] at h
          exact h
    right_inv σ := by
      change (if e = m.boundary.1 then σ else Equiv.refl _) = σ
      rw [if_pos rfl] }
  rw [DecoratedStableGraph.automorphismCount_eq_card, Fintype.card_congr iso]
  decide

private theorem numbered_at_lift {B : OrderedBoundary S} (m : Maps (bare Γ) H)
    (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (hv : H.graph.vertexCount = 2) (he : H.graph.edgeCount = 1) (hg : H.graph.totalGenus = 1)
    (hb : B.graph.vertexCount = 1) :
    (H.automorphismCount : ℚ) • numbered (bare Γ) H B =
      markedContribution m := by
  obtain ⟨fm,mm,gm⟩ := hc
  have pm := profile m fm ⟨fm,mm,gm⟩ k hv he hg hb
  apply numbered_of_orbit B m ⟨fm,mm,gm⟩ k
  rintro n ⟨fn,mn,gn⟩ kn
  have pn := profile n fn ⟨fn,mn,gn⟩ kn hv he hg hb
  let i := liftIso m n fm fn pm pn he mm mn
  let a : Aut (bare Γ) := bareIso i.graphIso
  refine ⟨a, Maps.ext i.boundary ?_⟩
  ext u : 1
  change a • m.input ((1 : Aut H)⁻¹ • u) = _
  rw [inv_one, one_smul]
  exact i.input u

/-- At any admitted bare incidence of a genus-one separating input and an
ordered handle, the full raw numbered coefficient is one. No old marking
is required on the elliptic side. -/
theorem raw_numbered {B : OrderedBoundary S} (m : Maps (bare Γ) (bare Δ))
    (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (hv : Δ.vertexCount = 2) (he : Δ.edgeCount = 1) (hg : Δ.totalGenus = 1)
    (hb : B.graph.vertexCount = 1) :
    ((bare Δ).automorphismCount : ℚ) • numbered (bare Γ) (bare Δ) B =
      Finsupp.single (term (bare Γ) m.boundary 0) 1 := by
  rw [numbered_at_lift m hc k hv he hg hb]
  obtain ⟨v,_,_⟩ := (show ContractsTo m from hc)
  exact bareContribution Δ m v (transverse_of_two m (profile m v hc k hv he hg hb).edges he)

/-- A single admissible lift computes the entire finite raw pullback of a decorated
elliptic tail. Its full transferred polynomial is retained with orbit multiplicity one. -/
theorem rawBasis_at_lift {B : OrderedBoundary S} (m : Maps (bare Γ) H)
    (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (hv : H.graph.vertexCount = 2) (he : H.graph.edgeCount = 1) (hg : H.graph.totalGenus = 1)
    (hb : B.graph.vertexCount = 1) {g : ℕ} (hΔ : H.graph.totalGenus = g) :
    rawBasis (TautologicalStratum.mk H hΔ) B =
      markedContribution m := by
  classical
  subst g
  let target := TautologicalStratum.mk (bare Γ) (GiventalRefinementEnumeration.totalGenus m hc)
  have included : target ∈ candidates H := eligible_mem m hc
  have unique (x) (hx : x ∈ candidates H) (hne : x ≠ target) :
      coefficient x H B = 0 := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    revert hne
    induction y using Quotient.inductionOn with
    | _ P =>
      intro hne
      change numbered (bare P.1.graph) H B = 0
      unfold numbered
      suffices (∑ n : Maps (bare P.1.graph) H
          with ContractsTo n ∧ Nonempty (B.Contraction n.boundary), markedContribution n) = 0 by
        rw [this, smul_zero]
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨cn,⟨kn⟩⟩ := (Finset.mem_filter.mp hn).2
      obtain ⟨fn,mn,gn⟩ := cn
      obtain ⟨fm,mm,gm⟩ := hc
      let pn := profile n fn ⟨fn,mn,gn⟩ kn hv he hg hb
      let pm := profile m fm ⟨fm,mm,gm⟩ k hv he hg hb
      let i := liftIso n m fn fm pn pm he mn mm
      exact (hne (TautologicalStratum.mk_eq_mk _ _ ⟨bareIso i.graphIso⟩)).elim
  change (H.automorphismCount : ℚ) • expansion H B = _
  rw [expansion, Finset.sum_eq_single_of_mem target included unique]
  exact numbered_at_lift m hc k hv he hg hb

/-- A single admissible lift computes the entire finite raw pullback of a bare
separating elliptic divisor. Every other bare incidence class has zero coefficient. -/
theorem rawBasis_of_lift {B : OrderedBoundary S} (m : Maps (bare Γ) (bare Δ))
    (hc : ContractsTo m) (k : B.Contraction m.boundary)
    (hv : Δ.vertexCount = 2) (he : Δ.edgeCount = 1) (hg : Δ.totalGenus = 1)
    (hb : B.graph.vertexCount = 1) {g : ℕ} (hΔ : Δ.totalGenus = g) :
    rawBasis (TautologicalStratum.mk (bare Δ) hΔ) B =
      Finsupp.single (term (bare Γ) m.boundary 0) 1 := by
  rw [rawBasis_at_lift m hc k hv he hg hb hΔ]
  obtain ⟨v,_,_⟩ := (show ContractsTo m from hc)
  exact bareContribution Δ m v (transverse_of_two m (profile m v hc k hv he hg hb).edges he)

end AxiomaticGW.GKM.GiventalHandleTailMultiplicity

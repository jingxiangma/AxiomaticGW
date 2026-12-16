/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleExpansion
public import AxiomaticGW.GKM.GiventalHandleTransverseElliptic
public import AxiomaticGW.GKM.GiventalHandleCutInjective

/-! # The elliptic transverse sum indexed by its geometric boundary divisors

Normalizing the marked graph and gluing its two numbered branches back
identifies the finite set of transverse outputs with the labelled geometric
partitions of the old markings. This identification respects multiplicities
even if a candidate admits a nontrivial edge permutation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandlePartitions
open GiventalNodeOrbits GiventalRefinementTerms GiventalRefinementOrbits
open GiventalRefinementEnumeration GiventalRefinementHandleRealization
open GiventalHandleTransverse GiventalEllipticHandleExpansion GiventalEllipticSelfPullback
variable {S : Type} [Fintype S]

/-- The ordered marked incidence associated to a geometric partition. -/
def incidence (n : ℕ) (e : Old n ≃ S) (i : Index n) : MarkedClass S :=
  term (bare (labelled n e i).expression.nonseparating.graph.graph) (gluedFlag n e i) 0

private theorem incidence_injective (n : ℕ) (e : Old n ≃ S) :
    Function.Injective (incidence n e) := by
  intro i j eq
  have h := congrArg (cutStratum 0) eq
  change cutStratum 0 (term _ _ _) = cutStratum 0 (term _ _ _) at h
  rw [cut_elliptic_labelled, cut_elliptic_labelled] at h
  exact stratum_injective n e (Option.some.inj h)

private theorem shape_iso {Γ Δ : StableGraphCode S} (i : Γ.Iso Δ) (sh : Shape Δ) : Shape Γ := by
  refine ⟨i.edgeCount_eq.trans sh.1, ?_⟩
  rcases sh.2 with one | ⟨two,par⟩
  · exact Or.inl (i.vertexCount_eq.trans one)
  · refine Or.inr ⟨i.vertexCount_eq.trans two, fun j ↦ ?_⟩
    let ends := Equiv.ofBijective (Δ.endpoint (i.edgeEquiv j)) (par _)
    have h (b : Fin 2) : Γ.endpoint j b =
        ((i.branchEquiv j).trans (ends.trans i.vertexEquiv.symm)) b := by
      apply i.vertexEquiv.injective
      exact (i.endpoint_comm j b).trans (i.vertexEquiv.apply_symm_apply _).symm
    rw [funext h]
    exact Equiv.bijective _

private theorem connected (Γ : StableGraphCode S) (sh : Shape Γ) (j : Fin Γ.edgeCount) :
    Γ.ConnectedAway j := by
  obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin Γ.edgeCount) by rw [Fintype.card_fin, sh.1]; decide) j
  intro v w
  rcases sh.2 with one | ⟨_,par⟩
  · have eq : v = w := by apply Fin.ext; have := v.isLt; have := w.isLt; omega
    exact eq ▸ Relation.ReflTransGen.refl
  · obtain ⟨a,rfl⟩ := (par k).surjective v
    obtain ⟨b,rfl⟩ := (par k).surjective w
    fin_cases a <;> fin_cases b
    · exact .refl
    · exact .single ⟨⟨k,hk⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨⟨k,hk⟩,Or.inr ⟨rfl,rfl⟩⟩
    · exact .refl

private theorem mem_of_shape (Γ Δ : StableGraphCode S) (t : Flag (bare Γ))
    (de : Δ.edgeCount = 1) (hg : Γ.totalGenus = Δ.totalGenus) (sh : Shape Γ) :
    term (bare Γ) t 0 ∈ transverse Δ := by
  classical
  let y := TautologicalStratum.mk (bare Γ) hg
  have hy : y ∈ candidates (bare Δ) := by
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, rfl⟩
    apply TautologicalStratum.mk_mem_boundedStrata
    change (bare Γ).codimension ≤ Δ.edgeCount + 1
    rw [bare_codimension, sh.1, de]
  have rep : y.out.1.Isomorphic (bare Γ) := Quotient.exact (Quotient.out_eq y)
  obtain ⟨a⟩ := rep
  have shape' := shape_iso a.graphIso sh
  refine Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,shape'⟩, ?_⟩
  let b := bareIso a.graphIso.symm
  refine Finset.mem_image.mpr ⟨flagIso b t,Finset.mem_univ _, ?_⟩
  symm
  exact Quotient.sound ⟨{
    graphIso := a.graphIso.symm
    legPsiPower_comm := fun _ ↦ rfl
    kappaPower_comm := fun _ _ ↦ rfl
    halfEdgePsiPower_comm := fun _ _ ↦ rfl }, rfl⟩

open Classical in
/-- No normalized geometric partition is lost or counted twice in the finite
formal transverse enumeration. -/
theorem transverse_eq_image (Δ : StableGraphCode S) (de : Δ.edgeCount = 1)
    (hg : Δ.totalGenus = 1) (n : ℕ) (e : Old n ≃ S) :
    transverse Δ = Finset.univ.image (incidence n e) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨y,hy,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
    have sh := (Finset.mem_filter.mp hy).2
    obtain ⟨i,hi,_⟩ := cut_elliptic_unique y.out.1.graph t (connected _ sh t.1)
      sh (y.out.2.trans hg) n e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,
      GiventalHandleCutInjective.cut_injective (q := incidence n e i)
        (cut_elliptic_labelled n e i) hi⟩
  · intro hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    let x := (labelled n e i).expression.nonseparating
    exact mem_of_shape x.graph.graph Δ (gluedFlag n e i) de (x.graph_totalGenus.trans hg.symm)
      (labelled_shape n e i)

/-- Reindex an arbitrary additive observable on marked incidences by the actual
labelled normalization divisors. -/
theorem sum_transverse {A : Type*} [AddCommMonoid A] (Δ : StableGraphCode S)
    (de : Δ.edgeCount = 1) (hg : Δ.totalGenus = 1) (n : ℕ) (e : Old n ≃ S)
    (f : MarkedClass S → A) :
    ∑ q ∈ transverse Δ, f q = ∑ i : Index n, f (incidence n e i) := by
  classical
  rw [transverse_eq_image Δ de hg n e, Finset.sum_image (incidence_injective n e).injOn]

/-- Cutting the transverse contribution gives twice each geometric divisor in the
free strata module of the pointed rational normalization. -/
theorem cut_sum (Δ : StableGraphCode S) (de : Δ.edgeCount = 1)
    (hg : Δ.totalGenus = 1) (n : ℕ) (e : Old n ≃ S) :
    cut 0 (∑ q ∈ transverse Δ, Finsupp.single q (2 : ℚ)) =
      ∑ i : Index n, (2 : ℚ) • StrataModule.basis (labelled n e i).expression.stratum := by
  classical
  rw [map_sum, sum_transverse Δ de hg n e]
  apply Finset.sum_congr rfl
  intro i _
  rw [cut_single, incidence, cut_elliptic_labelled, Option.elim_some]

end AxiomaticGW.GKM.GiventalEllipticHandlePartitions

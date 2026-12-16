/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseExpansion
public import AxiomaticGW.GKM.GiventalHandleSelfNormal

/-! # The two-loop incidence in the ordered handle self-intersection

On a unique vertex the two edges can be permuted and each of their branches
exchanged independently. Four choices of cut flag and two orders for the
remaining input edge cancel the eight automorphisms. The raw output cuts to
one copy of the irreducible divisor on the connected normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleDoubleLoop
open GiventalHandleTransverse GiventalBoundaryType GiventalRefinementOrbits
open GiventalBoundaryLifts GiventalNodeOrbits GiventalRefinementTransport
open GiventalRefinementEnumeration GiventalRefinementTerms GiventalRefinementHandleRealization
open GiventalNodeFactorization

variable {S : Type} [Fintype S] (Γ : StableGraphCode S) (hv : Γ.vertexCount = 1)

include hv

private theorem vertex_eq (v w : Fin Γ.vertexCount) : v = w := by
  exact (finCongr hv).injective (Subsingleton.elim _ _)

private def permute (p : Equiv.Perm (Fin Γ.edgeCount)) (b : Fin Γ.edgeCount → Equiv.Perm (Fin 2)) :
    (bare Γ).Iso (bare Γ) :=
  bareIso {
    vertexEquiv := Equiv.refl _
    edgeEquiv := p
    branchEquiv := b
    legVertex_comm := fun _ ↦ rfl
    endpoint_comm := fun _ _ ↦ vertex_eq Γ hv _ _
    genus_comm := fun _ ↦ rfl }

/-- The full symmetry order of an undecorated pair of loops on a single vertex,
including arbitrary labelled external markings and any stable vertex genus. -/
theorem automorphismCount (he : Γ.edgeCount = 2) : (bare Γ).automorphismCount = 8 := by
  let G := bare Γ
  letI := DecoratedStableGraph.isoFintype G G
  let e : G.Iso G ≃ Equiv.Perm (Fin Γ.edgeCount) × (Fin Γ.edgeCount → Equiv.Perm (Fin 2)) := {
    toFun i := (i.graphIso.edgeEquiv, i.graphIso.branchEquiv)
    invFun p := permute Γ hv p.1 p.2
    left_inv i := by
      apply DecoratedStableGraph.Iso.ext
      exact StableGraphCode.Iso.ext (Equiv.ext (fun _ ↦ vertex_eq Γ hv _ _)) rfl rfl
    right_inv _ := rfl }
  rw [DecoratedStableGraph.automorphismCount_eq_card, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, he]
  decide

private theorem bare_term_eq (t u : Flag (bare Γ)) : term (bare Γ) t 0 = term (bare Γ) u 0 := by
  classical
  let a := permute Γ hv (Equiv.swap t.1 u.1) (fun _ ↦ Equiv.swap t.2 u.2)
  have hu : a • t = u := Prod.ext (Equiv.swap_apply_left ..) (Equiv.swap_apply_left ..)
  simpa only [hu, Finsupp.mapDomain_zero] using (term_renumber a t 0).symm

/-- The automorphism denominator cancels all four cut flags and the two
possible input identifications in the transverse weight. -/
theorem rawWeight_doubleLoop (he : Γ.edgeCount = 2) (t : Flag (bare Γ)) :
    rawWeight Γ = Finsupp.single (term (bare Γ) t 0) 1 := by
  classical
  have count : Fintype.card (Flag (bare Γ)) = 4 := by
    change Fintype.card (Fin Γ.edgeCount × Fin 2) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, he]
  have sum : (∑ u : Flag (bare Γ), (2 : ℕ) • Finsupp.single (term (bare Γ) u 0) (1 : ℚ)) =
      (8 : ℚ) • Finsupp.single (term (bare Γ) t 0) 1 := by
    simp_rw [fun u ↦ bare_term_eq Γ hv u t]
    rw [Finset.sum_const, Finset.card_univ, count, smul_smul]
    norm_num
  rw [rawWeight, sum, automorphismCount Γ hv he, smul_smul]
  norm_num

/-- The actual raw enumerator at a double-loop incidence consists of one marked
class. This counts all four cut flags and both orders of the submitted loop. -/
theorem raw_numbered (he : Γ.edgeCount = 2) (H : StableGraphCode S) (B : OrderedBoundary S)
    (hhv : H.vertexCount = 1) (hhe : H.edgeCount = 1) (hb : B.graph.vertexCount = 1)
    (gh : Γ.totalGenus = H.totalGenus) (gb : Γ.totalGenus = B.graph.totalGenus)
    (t : Flag (bare Γ)) :
    ((bare H).automorphismCount : ℚ) • numbered (bare Γ) (bare H) B =
      Finsupp.single (term (bare Γ) t 0) 1 := by
  rw [← rawWeight_doubleLoop Γ hv he t, rawWeight,
    numbered_bare H B ⟨he, Or.inl hv⟩ hhv hhe hb gh gb, smul_smul]
  congr 1
  have h : ((bare H).automorphismCount : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bare H).automorphismCount_pos.ne'
  field_simp

private theorem vertex_genus {g : ℕ} (he : Γ.edgeCount = 2)
    (hg : Γ.totalGenus = g + 1 + 1) (v : Fin Γ.vertexCount) : Γ.genus v = g := by
  have sum : (∑ w, Γ.genus w) = Γ.genus v :=
    Finset.sum_eq_single v (fun w _ hw ↦ (hw (vertex_eq Γ hv w v)).elim)
      (fun hn ↦ (hn (Finset.mem_univ _)).elim)
  rw [StableGraphCode.totalGenus, sum, StableGraphCode.firstBetti, hv, he] at hg
  omega

variable {g : ℕ} (s : StableArity (g + 1 + 1) S)

/-- Raw nonseparating divisor on the normalization, carrying both new markings. -/
abbrev survivingLoop : GluingExpression (g + 1) (Option (Option S)) :=
  loop (StableArity.double_option_iff.mpr (StableArity.double_option_iff.mpr s))

/-- Whichever flag is opened, the ordered normalization is the raw gluing
of the fundamental genus-g corolla, with the old labels and both new legs. -/
theorem cut_term (he : Γ.edgeCount = 2) (hg : Γ.totalGenus = g + 1 + 1) (t : Flag (bare Γ)) :
    cutStratum (g + 1) (term (bare Γ) t 0) =
      some (survivingLoop s).stratum := by
  let D := decorate (bare Γ) 0
  let L := survivingLoop s
  have hc : D.graph.ConnectedAway t.1 := fun v w ↦ vertex_eq Γ hv v w ▸ .refl
  have ec := (cut_edge (G := D) t hc he).1
  rw [term, cutStratum_mk (g + 1) D t hg hc]
  apply congrArg some
  apply TautologicalStratum.mk_eq_mk
  have half (j : Fin 1) (b : Fin 2) : L.graph.halfEdgePsiPower j b = 0 := by
    fin_cases j; fin_cases b <;> rfl
  refine ⟨{
    graphIso := {
      vertexEquiv := finCongr hv
      edgeEquiv := finCongr ec
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun _ _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      genus_comm := fun v ↦ (vertex_genus Γ hv he hg v).symm }
    kappaPower_comm := fun _ _ ↦ rfl
    halfEdgePsiPower_comm := fun j b ↦ half (finCongr ec j) b
    legPsiPower_comm := ?_ }⟩
  intro m
  rw [orderedCut_legPsi]
  rcases m with _ | (_ | m) <;> rfl

/-- Cut the full raw coefficient at the sole-vertex incidence. It contributes
one raw irreducible divisor on the normalization, in the free strata module. -/
theorem cut_raw_numbered (he : Γ.edgeCount = 2) (hg : Γ.totalGenus = g + 1 + 1)
    (t : Flag (bare Γ)) :
    let B := OrderedBoundary.handle s
    cut (g + 1) (((bare B.graph).automorphismCount : ℚ) • numbered (bare Γ) (bare B.graph) B) =
      StrataModule.basis
        (survivingLoop s).stratum := by
  dsimp only
  have gb : Γ.totalGenus = (OrderedBoundary.handle s).graph.totalGenus :=
    hg.trans (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus.symm
  rw [raw_numbered Γ hv he _ _ rfl rfl rfl gb gb t, cut_single, cut_term Γ hv s he hg,
    Option.elim_some, one_smul]

omit hv

open GiventalHandleSelfNormal (loopGraph)

/-- Close the two branch pairs of the bare genus-g corolla. -/
def expression : GluingExpression (g + 1 + 1) S :=
  (survivingLoop s).nonseparating

/-- The numbered search stores each bare incidence only once, independently
of how its two edges and four branches were submitted. -/
def candidate : TautologicalStratum (loopGraph s).graph.totalGenus S :=
  TautologicalStratum.mk (bare (expression s).graph.graph)
    ((expression s).graph_totalGenus.trans
      (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus.symm)

open Classical in
/-- All bare one-vertex two-edge candidates of the actual search form a singleton. -/
theorem candidates_singleton :
    (candidates (loopGraph s)).filter (fun x ↦ x.edgeCount = 2 ∧ x.vertexCount = 1) =
      {candidate s} := by
  ext x
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, he, hv⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    induction y using Quotient.inductionOn with
    | _ P =>
      let Γ := P.1.graph
      change Γ.edgeCount = 2 at he
      change Γ.vertexCount = 1 at hv
      have hg : Γ.totalGenus = g + 1 + 1 :=
        P.2.trans (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus
      apply TautologicalStratum.mk_eq_mk
      exact ⟨bareIso {
        vertexEquiv := finCongr hv
        edgeEquiv := finCongr he
        branchEquiv := fun _ ↦ Equiv.refl _
        legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
        endpoint_comm := fun _ _ ↦ @Subsingleton.elim (Fin 1) _ _ _
        genus_comm := fun v ↦ (vertex_genus Γ hv he hg v).symm }⟩
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨candidate s, ?_, rfl⟩, rfl, rfl⟩
    apply TautologicalStratum.mk_mem_boundedStrata
    rw [bare_codimension]
    exact le_rfl

/-- In the actual raw loop input the complete one-vertex sector is one
marked class, with either edge chosen as the distinguished handle. -/
theorem candidate_sum (t : Flag (bare (expression s).graph.graph)) :
    let H := loopGraph s
    let B := OrderedBoundary.handle s
    (2 : ℚ) • ∑ x ∈ (candidates H).filter (fun x ↦ x.edgeCount = 2 ∧ x.vertexCount = 1),
      coefficient x H B = Finsupp.single (term (bare (expression s).graph.graph) t 0) 1 := by
  dsimp only
  rw [candidates_singleton, Finset.sum_singleton]
  let Γ := (expression s).graph.graph
  let B := OrderedBoundary.handle s
  let H := loopGraph s
  let a : (bare B.graph).Iso H := {
    graphIso := StableGraphCode.Iso.refl _
    kappaPower_comm := fun _ _ ↦ rfl
    legPsiPower_comm := fun _ ↦ rfl
    halfEdgePsiPower_comm j b := by fin_cases j; fin_cases b <;> rfl }
  have order : (bare B.graph).automorphismCount = 2 :=
    a.automorphismCount_eq.trans (loop_automorphisms _)
  have gb := (expression s).graph_totalGenus.trans
    (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus.symm
  have fixed := raw_numbered Γ rfl rfl B.graph B rfl rfl rfl gb gb t
  rw [numbered_iso (DecoratedStableGraph.Iso.refl (bare Γ)) a, order, Nat.cast_ofNat] at fixed
  exact fixed

/-- Cutting the entire one-vertex sector of the raw loop-divisor pullback
gives the irreducible divisor with coefficient one, before any tautological relations. -/
theorem cut_candidate_sum :
    let H := loopGraph s
    let B := OrderedBoundary.handle s
    cut (g + 1) ((2 : ℚ) • ∑ x ∈ (candidates H).filter
      (fun x ↦ x.edgeCount = 2 ∧ x.vertexCount = 1), coefficient x H B) =
      StrataModule.basis
        (survivingLoop s).stratum := by
  dsimp only
  rw [candidate_sum s ((0 : Fin 2), (0 : Fin 2)), cut_single,
    cut_term _ rfl s rfl (expression s).graph_totalGenus, Option.elim_some, one_smul]

open GiventalRefinementPacket in
/-- Geometric realization of the enumerated double-loop contribution over
any rational coefficient algebra. -/
theorem realize_candidate_sum {K : Type*} [CommRing K] [Algebra ℚ K]
    {C : StableCurveCohomology K} (Z : StrataRealization C (g + 1) (Option (Option S))) :
    let H := loopGraph s
    let B := OrderedBoundary.handle s
    realize Z (extend K ((2 : ℚ) • ∑ x ∈ (candidates H).filter
      (fun x ↦ x.edgeCount = 2 ∧ x.vertexCount = 1), coefficient x H B)) =
      Z.map (StrataModule.basis
        (survivingLoop s).stratum) := by
  dsimp only
  rw [candidate_sum s ((0 : Fin 2), (0 : Fin 2)), extend, Finsupp.mapRange_single, map_one,
    realize_single, cut_term _ rfl s rfl (expression s).graph_totalGenus,
    Option.elim_some, one_smul]

end AxiomaticGW.GKM.GiventalHandleDoubleLoop

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketEllipticHandleComparison
public import AxiomaticGW.GKM.GiventalEllipticDivisorShapes
public import AxiomaticGW.GKM.GiventalHandleCutReglue
public import AxiomaticGW.GKM.GiventalHandleTailMultiplicity

/-! # First-order elliptic packets on the ordered handle

Normalizing a separating tail leaves its original labels on the rational
component and puts both ordered node flags on the formerly elliptic component.
This identifies its geometric restriction with one labelled rational bridge.
At first order the other connected strata are smooth or the bare loop.
At higher orders only nodal inputs of codimension at least two remain.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailCut

open GiventalNodeFactorization GiventalRationalTailRestriction GiventalRefinementHandleRealization
open GiventalRefinementPacket GiventalBoundaryType PsiBoundaryExpansion

variable {S M V : Type} [Fintype S] [Fintype M] [Fintype V]

/-- The ordered rational bridge after opening the handle on the elliptic
component of the input tail. The right component retains exactly its old labels. -/
def cutTail (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S) :
    GluingExpression 0 (Option (Option S)) :=
  (bridge (l := 0) (StableArity.double_option_iff.mpr h) k).relabel (cutLabels e)

/-- Equality of rational graph sums asserting that opening the handle gives the cut tail once. -/
def CutComparison (s : StableArity 1 S) (h : StableArity 1 (Option M))
    (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S) : Prop :=
  cut 0 (rawBasis (((bridge h k).relabel e).stratum) (OrderedBoundary.handle s)) =
    StrataModule.basis (cutTail h k e).stratum

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- The class of the normalized rational bridge realizes the actual pullback
of the genus-one tail. Base change forces both distinguished flags onto the main vertex. -/
theorem tail_pullback (s : StableArity 1 S) (h : StableArity 1 (Option M))
    (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S) (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (Z : ∀ l T, [Fintype T] → StrataRealization C l T)
    (ht : ((bridge h k).relabel e).Compatible Z F N) (hc : (cutTail h k e).Compatible Z F N) :
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis (((bridge h k).relabel e).stratum))) =
      (Z 0 _).map (StrataModule.basis (cutTail h k e).stratum) := by
  rw [GluingExpression.map_stratum_eq_classValue Z F N _ ht,
    GluingExpression.map_stratum_eq_classValue Z F N _ hc]
  exact nonseparating_divisor F B P Kψ hK h k e

/-- Gluing the distinguished labels of the rational split and cutting that ordered
edge gives precisely one copy of its basis class. -/
theorem cutComparison_of_single (s : StableArity 1 S) (h : StableArity 1 (Option M))
    (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (single : rawBasis (((bridge h k).relabel e).stratum) (OrderedBoundary.handle s) =
      Finsupp.single (GiventalHandleCutInjective.reglueClass (cutTail h k e).stratum) 1) :
    CutComparison s h k e := by
  rw [CutComparison, single, cut_single, GiventalHandleCutInjective.cut_reglue,
    Option.elim_some, one_smul]

end AxiomaticGW.GKM.GiventalEllipticTailCut

namespace AxiomaticGW.GKM.GiventalEllipticTailCut

open GiventalBoundaryContraction GiventalBoundaryLifts GiventalNodeOrbits GiventalBoundaryType
open GiventalRefinementOrbits GiventalHandleTransverse GiventalHandleCutInjective
open GiventalNodeFactorization GiventalRationalTailRestriction
variable {S M V : Type} [Fintype S] [Fintype M] [Fintype V]
    (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)

/-- Reglue the two branches on the main component of the rational split. -/
abbrev sourceGraph := (cutTail h k e).graph.nonseparating

/-- The target separating graph retains exactly the bridge edge of the refinement. -/
abbrev targetGraph := ((bridge h k).relabel e).graph

/-- Assign the old bridge to the original edge and designate the newly glued edge
as the ordered handle, choosing branch zero at each edge. -/
def tailLift : Maps (bare (sourceGraph h k e).graph) (bare (targetGraph h k e).graph) :=
  twoEdgeMap rfl rfl (newFlag (cutTail h k e).graph) (Equiv.refl _)

private theorem tail_endpoint (b : Fin 2) :
    (sourceGraph h k e).graph.endpoint (tailLift h k e).boundary.1 b = (0 : Fin 2) := by
  fin_cases b <;> rfl

private theorem vertex_leg (s : S) :
    (sourceGraph h k e).graph.legVertex s = (targetGraph h k e).graph.legVertex s := by
  obtain ⟨z,rfl⟩ := e.surjective s
  cases z with
  | inl t =>
    have c : (cutLabels e).symm (some (some (e (.inl t)))) = .inl (some (some t)) :=
      (cutLabels e).symm_apply_eq.mpr rfl
    change (bridge (S := Option (Option M))
      (StableArity.double_option_iff.mpr h) k).graph.graph.legVertex
        ((cutLabels e).symm (some (some (e (.inl t))))) = (bridge h k).graph.graph.legVertex _
    rw [c, Equiv.symm_apply_apply]
    rfl
  | inr t =>
    have c : (cutLabels e).symm (some (some (e (.inr t)))) = .inr t :=
      (cutLabels e).symm_apply_eq.mpr rfl
    change (bridge (S := Option (Option M))
      (StableArity.double_option_iff.mpr h) k).graph.graph.legVertex
        ((cutLabels e).symm (some (some (e (.inr t))))) = (bridge h k).graph.graph.legVertex _
    rw [c, Equiv.symm_apply_apply]
    rfl

/-- Contracting only the new loop raises precisely the left vertex genus by one. -/
theorem tailLift_contracts : ContractsTo (tailLift h k e) := by
  classical
  let m := tailLift h k e
  let f : VertexMap m := {
    toFun := id
    incident := by
      intro u
      obtain ⟨i,b⟩ := u
      fin_cases i
      fin_cases b <;> rfl
    same := by
      intro v w
      rw [fiber_iff]
      refine ⟨?_, Or.inl⟩
      rintro (eq | ⟨_, hv, hw⟩)
      · exact eq
      · have at0 (x : Vertex (bare (sourceGraph h k e).graph)) (hx : AtBoundary m x) :
            x = (0 : Fin 2) :=
          hx.elim (fun hx ↦ hx.trans (tail_endpoint h k e 0))
            (fun hx ↦ hx.trans (tail_endpoint h k e 1))
        exact (at0 v hv).trans (at0 w hw).symm
    onto := Function.surjective_id }
  refine ⟨f, vertex_leg h k e, fun w ↦ ?_⟩
  have ht := transverse_of_two m (by rfl) (by rfl)
  have hg (v : Vertex (bare (sourceGraph h k e).graph)) :
      (sourceGraph h k e).graph.genus v = 0 := by fin_cases v <;> rfl
  rw [f.arithmeticGenus_eq]
  change (∑ v ∈ f.verticesOver w, (sourceGraph h k e).graph.genus v) + _ = _
  simp only [hg, Finset.sum_const_zero, zero_add, ht, not_false_eq_true, true_and]
  change (if (sourceGraph h k e).graph.endpoint (tailLift h k e).boundary.1 0 = w ∧
    (sourceGraph h k e).graph.endpoint (tailLift h k e).boundary.1 0 =
      (sourceGraph h k e).graph.endpoint (tailLift h k e).boundary.1 1 then 1 else 0) = _
  rw [tail_endpoint, tail_endpoint]
  fin_cases w <;> rfl

/-- The connected rational bridge left by the ordered cut contracts to the unique
genus-zero vertex of the prescribed elliptic boundary. -/
theorem tailLift_boundary (s : StableArity 1 S) :
    Nonempty ((OrderedBoundary.handle s).Contraction (tailLift h k e).boundary) := by
  let p (_ : Vertex (bare (sourceGraph h k e).graph)) :
      (OrderedBoundary.handle s).Vertex := (0 : Fin 1)
  refine ⟨{ vertex := p
            onto := ?_
            same := ?_
            first := rfl
            second := rfl
            markings := ?_
            genera := ?_ }⟩
  · intro w
    exact ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩
  · intro v w
    exact ⟨fun _ ↦ rfl, fun _ ↦ StableGraphCode.connectedAway_glued
      (cutTail h k e).graph.graph v w⟩
  · intro t
    exact Subsingleton.elim (α := Fin 1) _ _
  · intro w
    have hg : (sourceGraph h k e).graph.genus = (0 : Fin 2 → ℕ) := by
      funext v
      fin_cases v <;> rfl
    fin_cases w
    change ((Finset.univ.filter (fun _ : Fin 2 ↦ (0 : Fin 1) = 0)).sum
      (sourceGraph h k e).graph.genus +
        ((Finset.univ.filter (fun i : Fin 2 ↦ i ≠ 1 ∧ (0 : Fin 1) = 0)).card + 1 -
          (Finset.univ.filter (fun _ : Fin 2 ↦ (0 : Fin 1) = 0)).card)) = 0
    rw [hg]
    decide +kernel

private theorem decorations_zero {g : ℕ} (x : GluingExpression g S) :
    (∀ v j, x.graph.kappaPower v j = 0) ∧ (∀ s, x.graph.legPsiPower s = 0) ∧
      ∀ j b, x.graph.halfEdgePsiPower j b = 0 := by
  have hd := x.graph_codimension_eq_edgeCount
  rw [DecoratedStableGraph.codimension] at hd
  have hk : x.graph.kappaCodimension = 0 := by omega
  have hl : x.graph.legPsiCodimension = 0 := by omega
  have hf : x.graph.halfEdgePsiCodimension = 0 := by omega
  refine ⟨fun v j ↦ ?_, fun s ↦ Finset.sum_eq_zero_iff.mp hl s (Finset.mem_univ _),
    fun j b ↦ Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hf j (Finset.mem_univ _))
      b (Finset.mem_univ _)⟩
  have hv := Finset.sum_eq_zero_iff.mp hk v (Finset.mem_univ _)
  have h := Finsupp.single_le_sum (x.graph.kappaPower v) (g := fun i p ↦ (i : ℕ) * p)
    (fun _ _ ↦ Nat.zero_le _) j
  simp only [Finsupp.sum_single_index, Nat.mul_zero, hv, Nat.le_zero] at h
  exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt j.pos)

/-- The complete rational graph pullback of this bare elliptic separating divisor
is the single ordered edge obtained by gluing the cut bridge, with coefficient one. -/
theorem tail_rawBasis (s : StableArity 1 S) :
    GiventalRefinementPacket.rawBasis (((bridge h k).relabel e).stratum)
      (OrderedBoundary.handle s) =
        Finsupp.single (reglueClass (cutTail h k e).stratum) 1 := by
  let X := (bridge h k).relabel e
  let Y := (cutTail h k e).nonseparating
  have ht : X.stratum = TautologicalStratum.mk (bare X.graph.graph) X.graph_totalGenus := by
    obtain ⟨u,v,w⟩ := decorations_zero X
    apply Quotient.sound
    exact ⟨{ graphIso := StableGraphCode.Iso.refl _
             kappaPower_comm := fun j a ↦ (u j a).symm
             legPsiPower_comm := fun j ↦ (v j).symm
             halfEdgePsiPower_comm := fun j a ↦ (w j a).symm }⟩
  have hs : term (bare (sourceGraph h k e).graph) (tailLift h k e).boundary 0 =
      reglueClass (cutTail h k e).stratum := by
    obtain ⟨u,v,w⟩ := decorations_zero Y
    apply Quotient.sound
    exact ⟨{ graphIso := StableGraphCode.Iso.refl _
             kappaPower_comm := fun j a ↦ u j a
             legPsiPower_comm := fun j ↦ v j
             halfEdgePsiPower_comm := fun j a ↦ w j a }, rfl⟩
  obtain ⟨b⟩ := tailLift_boundary h k e s
  change GiventalRefinementPacket.rawBasis X.stratum _ = _
  rw [ht, ← hs]
  exact GiventalHandleTailMultiplicity.rawBasis_of_lift (tailLift h k e)
    (tailLift_contracts h k e) b rfl rfl X.graph_totalGenus rfl X.graph_totalGenus

/-- The on-the-nose combinatorial cut comparison for every labelled elliptic
separating divisor, including an elliptic component without old markings. -/
theorem comparison (s : StableArity 1 S) : CutComparison s h k e :=
  cutComparison_of_single s h k e (tail_rawBasis h k e s)

open GiventalRefinementHandleRealization GiventalRefinementPacket PsiBoundaryExpansion
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- Combinatorial equality of the ordered cut upgrades the two geometric
realizations to equality with the marked refinement graph sum. -/
theorem tail_comparison (s : StableArity 1 S) (h : StableArity 1 (Option M))
    (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S) (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (Z : ∀ l T, [Fintype T] → StrataRealization C l T)
    (ht : ((bridge h k).relabel e).Compatible Z F N) (hc : (cutTail h k e).Compatible Z F N) :
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis (((bridge h k).relabel e).stratum))) =
      realize (Z 0 (Option (Option S)))
        (extend K (rawBasis (((bridge h k).relabel e).stratum) (OrderedBoundary.handle s))) := by
  rw [realize_extend, comparison h k e s]
  exact tail_pullback s h k e B P Kψ hK Z ht hc

end AxiomaticGW.GKM.GiventalEllipticTailCut

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization GiventalEllipticSelfPullback GiventalEllipticDivisorShapes
open GiventalEllipticTailCut PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : Λ) (hb : β ∈ D.bounded E) {S : Type} [Fintype S]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}

variable (U : ForgetfulPushforward C I) (ψ : PsiClasses C)
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (hc : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).CorollaForgetfulCompatible (Z l (Option V)) U s)
    (hp : ∀ l (V : Type) [Fintype V] (s : StableArity l V), (Z l V).LegPsiCompatible ψ s)
    (h₁ : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).map (StrataModule.basis (TautologicalStratum.fundamental l V s)) = 1)
    (s : StableArity 1 S) (hz : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (j : ℕ) (labels : Old j ≃ S)
    (hsep : ∀ i, (labelled j labels i).expression.Compatible Z F N)
    (tail : ∀ {M V : Type} [Fintype M] [Fintype V] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S),
      ((bridge h k).relabel e).Compatible Z F N ∧ (cutTail h k e).Compatible Z F N)

include Sq hK H G hc hp h₁ hz hsep tail

open Classical in
/-- At any jet order the full class discrepancy is supported on nodal inputs
of codimension at least two, with their actual surface and curve-class coefficients. -/
theorem surface_elliptic_handle_higher_order (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let L := realize (Z 0 (Option (Option S)))
    let d := StableArity.dimension 0 (Option (Option S))
    let xs := (frame.surfaceBoundaryInputs c β hb 1 d a).filter
      (fun x ↦ 0 < x.edgeCount ∧ 1 < x.codimension)
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) -
      L (frame.surfaceBoundaryCurve c β hb 1 a B) =
      ∑ x ∈ xs, frame.surfaceTermWeight c β hb x a •
        (C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) -
          L (extend K (rawBasis x B))) := by
  dsimp only
  rw [frame.surface_elliptic_handle_remaining c β hb U ψ Sq Kψ hK H G Z hc hp h₁ s hz j labels
    hsep a]
  symm
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨member, edge, high⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨fun eq ↦ ?_, Finset.mem_filter.mpr ⟨member, edge⟩⟩
    rw [eq] at high
    have hcod := (EllipticDivisor.loop (S := S)).source_codimension s
    change (loop (StableArity.double_option_iff.mpr s)).stratum.codimension = 1 at hcod
    omega
  intro x hx hlo
  obtain ⟨notLoop, mem⟩ := Finset.mem_erase.mp hx
  obtain ⟨mem, edge⟩ := Finset.mem_filter.mp mem
  have bound : x.codimension ≤ 1 := le_of_not_gt fun hi ↦
    hlo (Finset.mem_filter.mpr ⟨mem, edge, hi⟩)
  have hd : x.codimension = 1 := by
    by_contra! other
    have z := GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero s x (by omega)
    rw [z] at edge
    exact (Nat.lt_irrefl 0) edge
  obtain ⟨d, hd⟩ := exists_source s x hd
  subst x
  cases d with
  | kappa => exact False.elim ((Nat.lt_irrefl 0) edge)
  | psi i => exact False.elim ((Nat.lt_irrefl 0) edge)
  | loop => exact False.elim (notLoop rfl)
  | tail h k e =>
    obtain ⟨ht, hcut⟩ := tail h k e
    have eq := tail_comparison s h k e G ψ Kψ hK Z ht hcut
    change _ • (C.nonseparating 0 S s ((Z 1 S).map
      (StrataModule.basis (((bridge h k).relabel e).stratum))) -
      realize (Z 0 _) (extend K (rawBasis (((bridge h k).relabel e).stratum)
        (OrderedBoundary.handle s)))) = 0
    rw [eq, sub_self, smul_zero]

/-- If the jet or normalization dimension restricts contributions to first order,
the entire elliptic GKM packet satisfies the ordered handle comparison from the
source and target gluing realizations of its separating tails. -/
theorem surface_elliptic_handle_first_order
    (order : min n (StableArity.dimension 0 (Option (Option S))) ≤ 1)
    (a : S → ι → NovikovSeries D K) :
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) =
      realize (Z 0 (Option (Option S))) (frame.surfaceBoundaryCurve c β hb 1 a
        (OrderedBoundary.handle s)) := by
  classical
  apply sub_eq_zero.mp
  rw [frame.surface_elliptic_handle_higher_order c β hb U ψ Sq Kψ hK H G Z hc hp h₁ s hz
    j labels hsep tail a]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨mem, _, high⟩ := Finset.mem_filter.mp hx
  obtain ⟨ord, dim, _⟩ := (frame.mem_surfaceBoundaryInputs c β hb a x).mp mem
  exact (not_lt_of_ge ((le_min ord dim).trans order) high).elim

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

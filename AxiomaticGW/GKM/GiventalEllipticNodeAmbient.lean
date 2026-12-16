/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeRealization

/-! # Comparing the elliptic single-node cut against all ambient classes

Closing a transverse bridge restores two parallel internal edges. Exchanging
them identifies the attaching cotangents with the two exterior cotangents
after pushforward. Consequently the formal and geometric self-restrictions
have the same pushforward and the same pairing with every ambient pullback.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticNodeAmbient

open GiventalEllipticSelfPullback GiventalEllipticNodeExcess GiventalHandleDecoratedLoop
open GiventalEllipticDecoratedLoopPartitions GiventalEllipticNodeRealization
open GiventalRefinementOrbits GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization PsiBoundaryExpansion TautologicalStratum

variable {S : Type} [Fintype S]

private def edgeExchange (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    let Γ := (labelled n e i).expression.nonseparating.graph.graph
    Γ.Iso Γ := by
  let Γ := (labelled n e i).expression.nonseparating.graph.graph
  let ends (k : Fin 2) : Fin 2 ≃ Fin 2 := Equiv.ofBijective (Γ.endpoint k) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    exact (show ∀ (f : Fin 2 → Fin 2), f 0 ≠ f 1 → Function.Injective f by decide +kernel)
      (Γ.endpoint k) ((parallel_edges n e i).2.2 k))
  let sw := Equiv.swap (0 : Fin 2) 1
  exact {
    vertexEquiv := Equiv.refl _
    edgeEquiv := sw
    branchEquiv := fun k ↦ (ends k).trans (ends (sw k)).symm
    legVertex_comm := fun _ ↦ rfl
    endpoint_comm := fun k b ↦ ((ends (sw k)).apply_symm_apply (ends k b)).symm
    genus_comm := fun _ ↦ rfl }

/-- Once the ordered handle has been closed, exchanging the two parallel edges
takes a cotangent on the retained attaching flag to the exterior flag lying on
the same component. The sum is independent of branch numbering. -/
theorem close_swap [DecidableEq S] (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    let q := labelled n e i
    (∑ d : Fin 2, StrataModule.basis (nodeStratum q d).nonseparating) =
      ∑ f : Fin 2, StrataModule.basis
        ((q.expression.stratum.addLegPsi (Pi.single (branchLabel f) 1)).nonseparating) := by
  let q := labelled n e i
  let z := edgeExchange n e i
  apply Fintype.sum_equiv (z.branchEquiv (0 : Fin 2))
  intro d
  apply congrArg StrataModule.basis
  let f := z.branchEquiv (0 : Fin 2) d
  let p : q.expression.CotangentDecoration :=
    (Option.elim' (if d = 0 then 1 else 0) (fun _ ↦ 0),
     Option.elim' (if d = 1 then 1 else 0) (fun _ ↦ 0))
  let G := q.expression.decoratedGraph p
  let X := q.expression.graph.addLegPsi (Pi.single (branchLabel f) 1)
  have legs (j : Option (Option S)) : G.legPsiPower j = 0 := by
    change ((bridge q.hl q.hr).decoratedGraph p).legPsiPower (q.labels.symm j) = 0
    cases q.labels.symm j <;> rfl
  have bare (j : Option (Option S)) : q.expression.graph.legPsiPower j = 0 := by
    change (bridge q.hl q.hr).graph.legPsiPower (q.labels.symm j) = 0
    cases q.labels.symm j <;> rfl
  have old (j : Option (Option S)) : X.legPsiPower j =
      (Pi.single (branchLabel f) 1 : Option (Option S) → ℕ) j := by
    change q.expression.graph.legPsiPower j + _ = _
    rw [bare, zero_add]
  have first (t : Fin 2) : G.nonseparating.halfEdgePsiPower (0 : Fin 2) t =
      if t = d then 1 else 0 := by
    change G.nonseparating.halfEdgePsiPower (Fin.castSucc (0 : Fin 1)) t = _
    rw [DecoratedStableGraph.nonseparating_halfEdgePsi_castSucc]
    fin_cases t <;> fin_cases d <;> rfl
  have second (t : Fin 2) : G.nonseparating.halfEdgePsiPower (1 : Fin 2) t = 0 := by
    fin_cases t
    · exact G.nonseparating_halfEdgePsi_last_zero.trans (legs _)
    · exact G.nonseparating_halfEdgePsi_last_one.trans (legs _)
  have extFirst (t : Fin 2) : X.nonseparating.halfEdgePsiPower (0 : Fin 2) t = 0 := by
    change X.nonseparating.halfEdgePsiPower (Fin.castSucc (0 : Fin 1)) t = _
    rw [DecoratedStableGraph.nonseparating_halfEdgePsi_castSucc]
    fin_cases t <;> rfl
  have extSecond (t : Fin 2) : X.nonseparating.halfEdgePsiPower (1 : Fin 2) t =
      if t = f then 1 else 0 := by
    fin_cases t
    · refine X.nonseparating_halfEdgePsi_last_zero.trans ((old _).trans ?_)
      generalize f = k
      fin_cases k <;> simp [branchLabel]
    · refine X.nonseparating_halfEdgePsi_last_one.trans ((old _).trans ?_)
      generalize f = k
      fin_cases k <;> simp [branchLabel]
  apply Quotient.sound
  refine ⟨{ graphIso := z
            kappaPower_comm := ?_
            legPsiPower_comm := ?_
            halfEdgePsiPower_comm := ?_ }⟩
  · intro v j
    change X.kappaPower v j = G.kappaPower v j
    change Fin 2 at v
    fin_cases v <;> rfl
  · intro j
    change X.legPsiPower (some (some j)) = G.legPsiPower (some (some j))
    rw [old, legs]
    generalize f = k
    fin_cases k <;> exact Pi.single_eq_of_ne (by intro eq; cases eq) _
  · intro k t
    change X.nonseparating.halfEdgePsiPower (z.edgeEquiv k) (z.branchEquiv k t) =
      G.nonseparating.halfEdgePsiPower k t
    change Fin 2 at k
    fin_cases k
    · have k₀ : z.edgeEquiv (0 : Fin 2) = (1 : Fin 2) := Equiv.swap_apply_left _ _
      refine (congrArg (fun k : Fin 2 ↦ X.nonseparating.halfEdgePsiPower k
        (z.branchEquiv (0 : Fin 2) t)) k₀).trans ((extSecond _).trans ?_)
      change (if z.branchEquiv (0 : Fin 2) t = z.branchEquiv (0 : Fin 2) d then 1 else 0) = _
      refine Eq.trans ?_ (first t).symm
      simp only [(z.branchEquiv (0 : Fin 2)).injective.eq_iff]
    · have k₁ : z.edgeEquiv (1 : Fin 2) = (0 : Fin 2) := Equiv.swap_apply_right _ _
      exact (congrArg (fun k : Fin 2 ↦ X.nonseparating.halfEdgePsiPower k
        (z.branchEquiv (1 : Fin 2) t)) k₁).trans ((extFirst _).trans (second t).symm)


attribute [local instance] strataRealizationModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} (P : PsiClasses C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V) (s : StableArity 1 S)
    (hp : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (A : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (n : ℕ) (e : Old n ≃ S)
    (hc : ∀ i, (labelled n e i).expression.Compatible Z F N)
    (hd : ∀ i, (labelled n e i).expression.CotangentCompatible Z P)

include hp A hc hd in
/-- For each split, re-closing the handle identifies the two attaching cotangents
with multiplication of its raw divisor by the sum of the two exterior cotangents. -/
theorem push_splitTerm (i : Index n) :
    let sn := StableArity.double_option_iff.mpr s
    let q := labelled n e i
    N.push 0 S s (splitTerm F P q) =
      N.push 0 S s (q.value F * (P.psi 0 _ sn none + P.psi 0 _ sn (some none))) := by
  classical
  let q := labelled n e i
  have hq : (Z 0 _).map (StrataModule.basis q.expression.stratum) = q.value F :=
    q.expression.map_stratum_eq_classValue Z F N (hc i)
  dsimp only [q] at hq
  have swap := congrArg (Z 1 S).map (close_swap n e i)
  dsimp only [StrataRealization.NonseparatingCompatible] at A
  simp only [map_sum] at swap
  simp_rw [A] at swap
  rw [← map_sum, realize_nodeStratum F N P Z _ (hc i) (hd i)] at swap
  simpa only [StrataRealization.map_addLegPsi_one _ P _ hp, hq, Fin.sum_univ_two,
    branchLabel, if_true, one_ne_zero, if_false, mul_add, map_add] using swap

include hp A hc hd in
/-- The full formal class lies in the kernel of raw elliptic gluing pushforward.
The transverse contributions cancel the signed normal square after closing both edges. -/
theorem push_value (B : GluingForgetfulCompatibility F N) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) :
    N.push 0 S s (GiventalEllipticNodeExcess.value F P s n e) = 0 := by
  let sn := StableArity.double_option_iff.mpr s
  let t := P.psi 0 _ sn none + P.psi 0 _ sn (some none)
  have h := labelled_psi F s B P K hK n e
  change t = ∑ i, (labelled n e i).value F at h
  have eq : (∑ i, N.push 0 S s (splitTerm F P (labelled n e i))) = N.push 0 S s (t ^ 2) := by
    simp_rw [push_splitTerm P Z s hp A n e hc hd]
    change (∑ i, N.push 0 S s ((labelled n e i).value F * t)) = _
    rw [← map_sum, ← Finset.sum_mul, ← h, pow_two]
  rw [GiventalEllipticNodeExcess.value, map_add, map_neg, map_sum, eq, neg_add_cancel]

include hp A hc hd in
/-- All factorial sums tested only at the old markings vanish. All such tests
are ambient pullbacks, even when the markings have different powers. -/
theorem pairing_old [Nontrivial R] (B : GluingForgetfulCompatibility F N) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (G : PointTarget.GenusZeroPsiFormula P I) (d : S → ℕ) :
    pairing n e (PsiClasses.nonseparatingPowers d) = 0 := by
  apply (algebraMap ℚ R).injective
  rw [map_zero, ← integrate_value F P G s, ← P.nonseparating_monomial 0 S s d, mul_comm,
    ← N.integrate_mul_push, push_value P Z s hp A n e hc hd B K hK, mul_zero, map_zero]

/-- Every actual elliptic self-restriction also vanishes after re-closing the
handle. This uses the projection formula and the bare elliptic self-restriction. -/
theorem push_actual (B : GluingForgetfulCompatibility F N) (x : C.H 0 (Option (Option S))) :
    N.push 0 S s (C.nonseparating 0 S s (N.push 0 S s x)) = 0 := by
  have eq := N.projection_formula 0 S s (N.push 0 S s x) 1
  rw [mul_one] at eq
  rw [eq, mul_comm, ← N.projection_formula, GiventalNonseparatingDivisors.elliptic_irreducible B,
    zero_mul, map_zero]

include hp A hc hd in
/-- The computed raw class and the geometric pullback of the same realized source
give equal pairings against *every* class pulled back from the ambient elliptic space. -/
theorem integrate_raw_ambient (B : GluingForgetfulCompatibility F N) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N)
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (b : Fin 2) (a : C.H 1 S) :
    let sn := StableArity.double_option_iff.mpr s
    let x := TautologicalStratum.mk (source s b) (loop sn).graph_totalGenus
    I.integrate 0 _ sn (C.nonseparating 0 S s a *
      realize (Z 0 _) (extend R (rawBasis x (.handle s)))) =
      I.integrate 0 _ sn (C.nonseparating 0 S s a *
        C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x))) := by
  classical
  dsimp only
  rw [realize_raw_labelled F N P Z s hp h₁ b n e hc hd, ← N.integrate_mul_push,
    push_value P Z s hp A n e hc hd B K hK, mul_zero, map_zero, source_eq_gluing s b, A, mul_comm]
  exact (GiventalNodalHandlePullback.elliptic_integrate_ambient B s _ a).symm

end AxiomaticGW.GKM.GiventalEllipticNodeAmbient

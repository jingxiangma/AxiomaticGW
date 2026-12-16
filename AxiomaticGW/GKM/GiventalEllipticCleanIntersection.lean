/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeRealization

/-! # The clean-intersection operator for an ordered elliptic handle

The diagonal and exchanged diagonal have normal Euler class
`-(ψ₊ + ψ₋)`. On each transverse splitting, restriction uses the other edge
of the two-edge graph. Each component exchanges its exterior handle flag
and its separating attaching point. The two source orientations act before
this restriction. The comparison with geometric pull–push is explicit input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticCleanIntersection

open GiventalEllipticSelfPullback GiventalEllipticNodeExcess GiventalHandleDecoratedLoop
open GiventalEllipticNodeRealization GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization
open scoped TensorProduct

variable {S : Type} [Fintype S]

/-- The two exterior normalization flags in component coordinates, allowing
either orientation of the labelled split. -/
def AreFlags (q : Split (Option (Option S))) (p : q.left × q.right) : Prop :=
  (q.labels (.inl p.1) = none ∧ q.labels (.inr p.2) = some none) ∨
  (q.labels (.inl p.1) = some none ∧ q.labels (.inr p.2) = none)

omit [Fintype S] in
/-- Opposite normalization flags give one marking on each component. -/
theorem exists_flags (q : Split (Option (Option S))) (h : q.side none ≠ q.side (some none)) :
    ∃ p, AreFlags q p := by
  change (q.labels.symm none).isRight ≠ (q.labels.symm (some none)).isRight at h
  cases hu : q.labels.symm none with
  | inl u =>
    cases hv : q.labels.symm (some none) with
    | inl v => exact (h (by rw [hu, hv]; rfl)).elim
    | inr v => exact ⟨(u,v), Or.inl
        ⟨(q.labels.symm_apply_eq.mp hu).symm, (q.labels.symm_apply_eq.mp hv).symm⟩⟩
  | inr v =>
    cases hu' : q.labels.symm (some none) with
    | inl u => exact ⟨(u,v), Or.inr
        ⟨(q.labels.symm_apply_eq.mp hu').symm, (q.labels.symm_apply_eq.mp hu).symm⟩⟩
    | inr w => exact (h (by rw [hu, hu']; rfl)).elim

/-- Each rational component has exactly one exterior flag of the ordered handle. -/
def flags (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    (labelled n e i).left × (labelled n e i).right :=
  (exists_flags _ (labelled_branches n e i)).choose

omit [Fintype S] in
theorem flags_spec (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    AreFlags _ (flags n e i) :=
  (exists_flags _ (labelled_branches n e i)).choose_spec

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I) (P : PsiClasses C)
    (s : StableArity 1 S)

/-- The pullback by the alternate contraction exchanges the gluing point on
each component with its exterior flag. Pushforward retains the original labels. -/
def alternate (q : Split (Option (Option S))) (p : q.left × q.right) :
    C.H 0 (Option (Option S)) →ₗ[R] C.H 0 (Option (Option S)) := by
  classical
  let f := C.rename 0 _ _ (q.hl.separating q.hr) ((StableArity.equiv q.labels).mp
    (q.hl.separating q.hr)) q.labels
  let L := C.rename 0 _ _ q.hl q.hl (Equiv.swap none (some p.1))
  let M := C.rename 0 _ _ q.hr q.hr (Equiv.swap none (some p.2))
  exact f.toLinearMap.comp ((F.push 0 0 _ _ q.hl q.hr).comp
    ((Algebra.TensorProduct.map L.toAlgHom M.toAlgHom).toLinearMap.comp
      ((C.separating 0 0 _ _ q.hl q.hr).toLinearMap.comp f.symm.toLinearMap)))

/-- The two proper projections of the clean self-fiber product, acting on every
normalization class with the excess Euler factor on its shared components. -/
def operator (n : ℕ) (e : Old n ≃ S) :
    C.H 0 (Option (Option S)) →ₗ[R] C.H 0 (Option (Option S)) :=
  let sn := StableArity.double_option_iff.mpr s
  let t := P.psi 0 _ sn none + P.psi 0 _ sn (some none)
  let reindex := C.rename 0 _ _ sn sn (swapDoubleOption S)
  let orderings := LinearMap.id + reindex.toLinearMap
  (LinearMap.mulLeft R (-t)).comp orderings +
    ∑ i, (alternate F (labelled n e i) (flags n e i)).comp orderings

/-- Geometric self-base-change for the actual ordered nonseparating gluing
and the two projections of its self-fiber product. -/
def CleanIntersection (N : NonseparatingPushforward C I) (n : ℕ) (e : Old n ≃ S) : Prop :=
  (C.nonseparating 0 S s).toLinearMap.comp (N.push 0 S s) = operator F P s n e

/-- On a transverse correspondence the exterior flag on either factor becomes
its separating attaching point. -/
theorem alternate_psi (q : Split (Option (Option S))) (p : q.left × q.right)
    (h : AreFlags q p) :
    let sn := StableArity.double_option_iff.mpr s
    alternate F q p (P.psi 0 _ sn none + P.psi 0 _ sn (some none)) = splitTerm F P q := by
  classical
  let sn := StableArity.double_option_iff.mpr s
  let f := C.rename 0 _ _ (q.hl.separating q.hr) sn q.labels
  have pull : f.symm (P.psi 0 _ sn none + P.psi 0 _ sn (some none)) =
      P.psi 0 _ (q.hl.separating q.hr) (.inl p.1) +
      P.psi 0 _ (q.hl.separating q.hr) (.inr p.2) := by
    apply f.injective
    rw [f.apply_symm_apply, map_add]
    rcases h with ⟨l,r⟩ | ⟨l,r⟩ <;> simp only [f, P.rename_psi, l, r, add_comm]
  change f (F.push 0 0 _ _ q.hl q.hr ((Algebra.TensorProduct.map _ _)
    (C.separating 0 0 _ _ q.hl q.hr (f.symm _)))) = _
  rw [pull, map_add, P.separating_psi_left, P.separating_psi_right, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp only [map_one]
  change f (F.push 0 0 _ _ q.hl q.hr
    ((C.rename 0 _ _ q.hl q.hl (Equiv.swap none (some p.1)) (P.psi 0 _ q.hl (some p.1)) ⊗ₜ[R] 1) +
    (1 ⊗ₜ[R] C.rename 0 _ _ q.hr q.hr (Equiv.swap none (some p.2))
      (P.psi 0 _ q.hr (some p.2))))) = _
  rw [P.rename_psi, P.rename_psi, Equiv.swap_apply_right, Equiv.swap_apply_right]
  rfl

/-- A unit insertion forgets the choice of other attaching points, leaving the
raw separating divisor. -/
theorem alternate_one (q : Split (Option (Option S))) (p : q.left × q.right) :
    alternate F q p 1 = q.value F := by
  simp only [alternate, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_one]
  rfl

/-- At the unit the two source orderings give twice the normal term and twice
every transverse divisor, with the coefficients of the independently known
elliptic divisor self-intersection. -/
theorem operator_one (n : ℕ) (e : Old n ≃ S) :
    let sn := StableArity.double_option_iff.mpr s
    operator F P s n e 1 = -(2 • (P.psi 0 _ sn none + P.psi 0 _ sn (some none))) +
      ∑ i, 2 • (labelled n e i).value F := by
  simp only [operator, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    AlgEquiv.toLinearMap_apply, map_one, LinearMap.sum_apply, LinearMap.mulLeft_apply,
    mul_one, map_add, alternate_one, two_nsmul, neg_add]

/-- The shared terms and all transverse terms of the arbitrary-class operator
specialize to the explicit one-cotangent graph expression. -/
theorem operator_psi (n : ℕ) (e : Old n ≃ S) (b : Fin 2) :
    let sn := StableArity.double_option_iff.mpr s
    operator F P s n e (P.psi 0 _ sn (branchLabel b)) = value F P s n e := by
  let sn := StableArity.double_option_iff.mpr s
  let t := P.psi 0 _ sn none + P.psi 0 _ sn (some none)
  let ψ := P.psi 0 _ sn (branchLabel b)
  let swap := C.rename 0 _ _ sn sn (swapDoubleOption S)
  have orders : ψ + swap ψ = t := by
    dsimp only [ψ, swap, t]
    rw [P.rename_psi]
    fin_cases b
    · rfl
    · exact add_comm _ _
  simp only [operator, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    AlgEquiv.toLinearMap_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply]
  change -t * (ψ + swap ψ) + ∑ i, alternate F (labelled n e i) (flags n e i) (ψ + swap ψ) = _
  rw [orders, neg_mul, ← pow_two]
  rw [GiventalEllipticNodeExcess.value]
  exact congrArg ((-(t ^ 2)) + ·) (Finset.sum_congr rfl
    (fun i _ ↦ alternate_psi F P s (labelled n e i) _ (flags_spec n e i)))

/-- Under clean base change the true geometric self-restriction has the computed
factorial-ratio pairing on every exterior cotangent monomial. -/
theorem integrate_psi (N : NonseparatingPushforward C I) (n : ℕ) (e : Old n ≃ S)
    (geometry : CleanIntersection F P s N n e) (G : PointTarget.GenusZeroPsiFormula P I)
    (b : Fin 2) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr s
    I.integrate 0 _ sn (C.nonseparating 0 S s (N.push 0 S s (P.psi 0 _ sn (branchLabel b))) *
      P.monomial 0 _ sn d) = algebraMap ℚ R (pairing n e d) := by
  let sn := StableArity.double_option_iff.mpr s
  have eq := LinearMap.congr_fun geometry (P.psi 0 _ sn (branchLabel b))
  change C.nonseparating 0 S s (N.push 0 S s _) = _ at eq
  dsimp only
  rw [eq, operator_psi F P s n e b, integrate_value F P G]

attribute [local instance] strataRealizationModule

/-- The general clean-intersection input identifies the full geometric class of
the singly decorated raw loop with its marked refinement computation, before testing. -/
theorem geometric_raw (N : NonseparatingPushforward C I) (n : ℕ) (e : Old n ≃ S)
    (geometry : CleanIntersection F P s N n e) (b : Fin 2)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    (hp : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (A : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (hc : ∀ i, (labelled n e i).expression.Compatible Z F N)
    (hd : ∀ i, (labelled n e i).expression.CotangentCompatible Z P) :
    let sn := StableArity.double_option_iff.mpr s
    let x := TautologicalStratum.mk (source s b) (loop sn).graph_totalGenus
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) =
      realize (Z 0 _) (extend R (rawBasis x (.handle s))) := by
  classical
  let sn := StableArity.double_option_iff.mpr s
  have eq := LinearMap.congr_fun geometry (P.psi 0 _ sn (branchLabel b))
  dsimp only
  rw [realize_raw_labelled F N P Z s hp h₁ b n e hc hd, source_eq_gluing s b, A,
    GiventalEllipticHandleEvaluation.rational_psi P _ _ _ hp h₁]
  exact eq.trans (operator_psi F P s n e b)

end AxiomaticGW.GKM.GiventalEllipticCleanIntersection

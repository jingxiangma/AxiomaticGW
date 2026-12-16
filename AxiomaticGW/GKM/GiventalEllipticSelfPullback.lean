/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Transverse divisors on a genus-one handle normalization

Start with the two ordered branches and the first old marking on a rational
component. Each further marking either joins a component of an existing
split or makes the first collision with one of the branches. This enumerates
the proper labelled partitions of the old markings between the branches. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticSelfPullback
open GiventalRationalTailRestriction PsiBoundaryExpansion

/-- Old markings consist of the first old label and `n` additional labels. -/
abbrev Old (n : ℕ) := ExtraMarkings n (Fin 1)

/-- The normalization with two ordered branches and the old markings. -/
abbrev Labels (n : ℕ) := ExtraMarkings n (Option (Option (Fin 1)))

/-- Identify the two persistent ordered branch labels with the usual cut convention. -/
def layout : (n : ℕ) → Option (Option (Old n)) ≃ Labels n
  | 0 => Equiv.refl _
  | n + 1 => (forgetNonseparatingEquiv (Old n)).trans (layout n).optionCongr

/-- A labelled, oriented splitting of a rational component into two stable components. -/
structure Split (U : Type) where
  /-- Old markings on the left, before adjoining its node flag. -/
  left : Type
  /-- Old markings on the right, before adjoining its node flag. -/
  right : Type
  [finiteLeft : Fintype left]
  [finiteRight : Fintype right]
  /-- Left vertex stability. -/
  hl : StableArity 0 (Option left)
  /-- Right vertex stability. -/
  hr : StableArity 0 (Option right)
  /-- Every exterior label of the source occurs on one of the two components. -/
  labels : left ⊕ right ≃ U

attribute [instance] Split.finiteLeft Split.finiteRight

namespace Split
variable {U : Type} [Fintype U]

/-- The side of the split containing a given marking. -/
def side (q : Split U) (u : U) : Bool := (q.labels.symm u).isRight

/-- Assigning the new marking to the indicated side adds one exterior label there. -/
def place (q : Split U) : Bool → Split (Option U)
  | false => ⟨Option q.left, q.right, q.hl.option, q.hr, leftLabels q.labels⟩
  | true => ⟨q.left, Option q.right, q.hl, q.hr.option, rightLabels q.labels⟩

omit [Fintype U] in
private theorem side_old (q : Split U) (b : Bool) (u : U) :
    (q.place b).side (some u) = q.side u := by
  cases b
  · change ((optionSumEquivLeft _ _) (some (q.labels.symm u))).isRight = (q.labels.symm u).isRight
    cases q.labels.symm u <;> rfl
  · change ((optionSumEquivRight _ _) (some (q.labels.symm u))).isRight = (q.labels.symm u).isRight
    cases q.labels.symm u <;> rfl

omit [Fintype U] in
private theorem side_new (q : Split U) (b : Bool) : (q.place b).side none = b := by
  cases b <;> rfl

/-- A rational tail whose two exterior markings are the old label `s` and the new one. -/
def collision [DecidableEq U] (h : StableArity 0 U) (s : U) : Split (Option U) :=
  ⟨{u : U // u ≠ s}, Bool, tailMainStable h s, tailStable, tailLabels s⟩

private theorem side_collision [DecidableEq U] (h : StableArity 0 U) (s u : U) :
    (collision h s).side (some u) = decide (u = s) := by
  change (if h : u = s then Sum.inr false else Sum.inl (⟨u,h⟩ : {t : U // t ≠ s})).isRight = _
  by_cases eq : u = s
  · rw [dif_pos eq, decide_eq_true eq]
    rfl
  · rw [dif_neg eq, decide_eq_false eq]
    rfl

end Split

/-- The next label either lies on either of the two existing components, or collides
with one of the two branches for the first time. -/
def Index : ℕ → Type
  | 0 => Empty
  | n + 1 => (Index n × Bool) ⊕ Bool

instance (n : ℕ) : Fintype (Index n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Index n × Bool) ⊕ Bool))

/-- The normalized rational curve always has at least three markings. -/
theorem stable (n : ℕ) : StableArity 0 (Labels n) :=
  (show StableArity 0 (Option (Option (Fin 1))) by norm_num [StableArity]).extraMarkings n

/-- The chosen branch, with `true` denoting the first branch. -/
def branch (n : ℕ) (b : Bool) : Labels n := layout n (if b then none else some none)

/-- The actual stable bridge corresponding to a placement history. -/
def split : (n : ℕ) → Index n → Split (Labels n)
  | 0, i => nomatch i
  | n + 1, .inl (i, b) => (split n i).place b
  | n + 1, .inr b =>
    letI := ExtraMarkings.decidableEq (Option (Option (Fin 1))) n
    Split.collision (stable n) (branch n b)

/-- Whether the old marking is on the same component as the first branch. -/
def assignment (n : ℕ) (i : Index n) (s : Old n) : Bool :=
  (split n i).side (layout n (some (some s))) == (split n i).side (branch n true)

private theorem branch_succ (n : ℕ) (b : Bool) : branch (n + 1) b = some (branch n b) := by
  cases b <;> rfl

private theorem branch_injective (n : ℕ) : Function.Injective (branch n) := by
  intro b c eq
  have h := (layout n).injective eq
  cases b <;> cases c <;> first | rfl | cases h

private theorem old_ne_branch (n : ℕ) (s : Old n) (b : Bool) :
    layout n (some (some s)) ≠ branch n b := by
  intro eq
  have h := (layout n).injective eq
  cases b <;> cases h

/-- The two ordered branches lie on opposite components of each listed split. -/
theorem branches_opposite (n : ℕ) (i : Index n) :
    (split n i).side (branch n true) ≠ (split n i).side (branch n false) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    rcases i with ⟨i,b⟩ | b
    · simpa only [split, branch_succ, Split.side_old] using ih i
    · simp only [split, branch_succ, Split.side_collision]
      simp only [(branch_injective n).eq_iff]
      cases b <;> decide

private theorem old_placement (n : ℕ) (i : Index n) (b : Bool) (x : Old n) :
    assignment (n + 1) (.inl (i,b)) (some x) = assignment n i x := by
  change (((split n i).place b).side (some (layout n (some (some x)))) ==
    ((split n i).place b).side (some (branch n true))) = _
  rw [Split.side_old, Split.side_old]
  rfl

private theorem new_placement (n : ℕ) (i : Index n) (b : Bool) :
    assignment (n + 1) (.inl (i,b)) none = (b == (split n i).side (branch n true)) := by
  change (((split n i).place b).side none == ((split n i).place b).side (some (branch n true))) = _
  rw [Split.side_new, Split.side_old]

private theorem old_collision (n : ℕ) (b : Bool) (x : Old n) :
    assignment (n + 1) (.inr b) (some x) = !b := by
  letI := ExtraMarkings.decidableEq (Option (Option (Fin 1))) n
  change ((Split.collision _ (branch n b)).side (some (layout n (some (some x)))) ==
    (Split.collision _ (branch n b)).side (some (branch n true))) = _
  simp only [Split.side_collision, (branch_injective n).eq_iff,
    decide_eq_false (old_ne_branch n x b)]
  cases b <;> decide

private theorem new_collision (n : ℕ) (b : Bool) : assignment (n + 1) (.inr b) none = b := by
  letI := ExtraMarkings.decidableEq (Option (Option (Fin 1))) n
  change (true == (Split.collision _ (branch n b)).side (some (branch n true))) = _
  simp only [Split.side_collision, (branch_injective n).eq_iff]
  cases b <;> decide

private theorem other {x b : Bool} (h : x ≠ b) : x = !b := by
  revert x b
  decide

private theorem sameSide_twice (x b : Bool) : ((x == b) == b) = x := by
  cases x <;> cases b <;> rfl

/-- Each of the two components contains an old label besides its distinguished branch. -/
theorem assignment_surjective (n : ℕ) (i : Index n) : Function.Surjective (assignment n i) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    rcases i with ⟨i,b⟩ | b
    · intro c
      obtain ⟨x, hx⟩ := ih i c
      exact ⟨some x, (old_placement n i b x).trans hx⟩
    · intro c
      by_cases eq : c = b
      · exact ⟨none, (new_collision n b).trans eq.symm⟩
      · exact ⟨some (ExtraMarkings.oldLabel n (0 : Fin 1)), (old_collision n b _).trans
          (other eq).symm⟩

private theorem mixed_ne (n : ℕ) (i : Index n) (a b : Bool) :
    assignment (n + 1) (.inl (i,a)) ≠ assignment (n + 1) (.inr b) := by
  intro eq
  obtain ⟨x, hx⟩ := assignment_surjective n i b
  have he := congrFun eq (some x)
  rw [old_placement, old_collision, hx] at he
  cases b <;> contradiction

/-- Distinct placement histories distinguish old-mark partitions in the labelled source. -/
theorem assignment_injective (n : ℕ) : Function.Injective (assignment n) := by
  induction n with
  | zero => exact fun i ↦ nomatch i
  | succ n ih =>
    intro u v eq
    rcases u with ⟨i,b⟩ | b <;> rcases v with ⟨j,c⟩ | c
    · have hij : assignment n i = assignment n j := by
        funext x
        simpa only [old_placement] using congrFun eq (some x)
      obtain rfl := ih hij
      have en := congrFun eq none
      rw [new_placement, new_placement] at en
      have bc := congrArg (· == (split n i).side (branch n true)) en
      rw [sameSide_twice, sameSide_twice] at bc
      exact bc ▸ rfl
    · exact (mixed_ne n i b c eq).elim
    · exact (mixed_ne n j c b eq.symm).elim
    · have bc := congrFun eq none
      rw [new_collision, new_collision] at bc
      exact congrArg Sum.inr bc

/-- Every partition of the old markings into two nonempty sides is represented
exactly once. The first side is the component carrying the first ordered branch. -/
theorem partition_unique (n : ℕ) (f : Old n → Bool) (hf : Function.Surjective f) :
    ∃! i, assignment n i = f := by
  suffices ex : ∃ i, assignment n i = f by
    obtain ⟨i, hi⟩ := ex
    exact ⟨i, hi, fun j hj ↦ assignment_injective n (hj.trans hi.symm)⟩
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hf true
    obtain ⟨y,hy⟩ := hf false
    rw [Subsingleton.elim x y, hy] at hx
    contradiction
  | succ n ih =>
    by_cases old : Function.Surjective (fun x : Old n ↦ f (some x))
    · obtain ⟨i,hi⟩ := ih _ old
      let v := (split n i).side (branch n true)
      refine ⟨.inl (i,f none == v), ?_⟩
      funext x
      cases x with
      | none => exact (new_placement n i _).trans (sameSide_twice _ _)
      | some x => exact (old_placement n i _ x).trans (congrFun hi x)
    · obtain ⟨b, missing⟩ := not_forall.mp old
      have hn : f none = b := by
        obtain ⟨x,hx⟩ := hf b
        cases x with
        | none => exact hx
        | some x => exact (missing ⟨x,hx⟩).elim
      refine ⟨.inr b, ?_⟩
      funext x
      cases x with
      | none => exact (new_collision n b).trans hn.symm
      | some x => exact (old_collision n b x).trans (other (fun eq ↦ missing ⟨x,eq⟩)).symm

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
  {I : StableCurveIntegration C} (F : SeparatingPushforward C I) {N : NonseparatingPushforward C I}

/-- Raw proper-gluing realization of a listed transverse component. -/
def Split.value {U : Type} [Fintype U] (q : Split U) : C.H 0 U := divisor F q.hl q.hr q.labels

private theorem sum_places {U : Type} [Fintype U] (B : GluingForgetfulCompatibility F N)
    (h : StableArity 0 U) (q : Split U) :
    (∑ b : Bool, (q.place b).value F) = C.forget 0 U h (q.value F) := by
  simp only [Fintype.sum_bool, Split.value]
  rw [forget_divisor F B]
  exact add_comm _ _

private theorem collision_value (n : ℕ) (b : Bool) :
    (split (n + 1) (.inr b)).value F =
      (@tailExpression 0 (Labels n) _ (ExtraMarkings.decidableEq (Option (Option (Fin 1))) n)
        (stable n) (branch n b)).classValue F N := by
  letI := ExtraMarkings.decidableEq (Option (Option (Fin 1))) n
  exact (tailPush_divisor F (stable n) (branch n b)).symm.trans
    (tailPush_one F N (stable n) (branch n b))

/-- The branch hit when this separating split is first created by a new marking. -/
def collisionBranch : (n : ℕ) → Index n → Bool
  | 0, i => nomatch i
  | n + 1, .inl (i, _) => collisionBranch n i
  | _ + 1, .inr b => b

/-- The original old mark lies opposite the branch whose cotangent contains this divisor. -/
theorem assignment_base (n : ℕ) (i : Index n) :
    assignment n i (ExtraMarkings.oldLabel n (0 : Fin 1)) = !(collisionBranch n i) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    rcases i with ⟨i, b⟩ | b
    · exact (old_placement n i b _).trans (ih i)
    · exact old_collision n b _

/-- The transverse bridge terms in the TRR expansion of one specified branch cotangent. -/
def branchDivisors (n : ℕ) (b : Bool) : Finset (Index n) :=
  Finset.univ.filter (fun i ↦ collisionBranch n i = b)

/-- The individual cotangent at an ordered branch. Among the proper partitions, its
summands have the other branch and the chosen original old mark on the opposite side. -/
theorem branch_psi_single (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (n : ℕ) (b : Bool) :
    P.psi 0 (Labels n) (stable n) (branch n b) =
      ∑ i ∈ branchDivisors n b, (split n i).value F := by
  simp only [branchDivisors, Finset.sum_filter]
  induction n with
  | zero =>
    rw [C.eq_zero_of_dimension_lt 0 _ (stable 0) 1 _ (P.psi_degree ..)
      (by norm_num [Labels, ExtraMarkings, StableArity.dimension])]
    change 0 = ∑ i : Empty, _
    exact (Finset.sum_of_isEmpty _).symm
  | succ n ih =>
    letI := ExtraMarkings.decidableEq (Option (Option (Fin 1))) n
    change _ = ∑ i : (Index n × Bool) ⊕ Bool, _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, branch_succ,
      K.psi_eq_forget_add_boundary 0 _ (stable n), hK, ← collision_value F n b (N := N),
      ih, map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : collisionBranch n i = b
      · simp only [hi, collisionBranch, ↓reduceIte, split]
        exact (sum_places F B (stable n) (split n i)).symm
      · simp only [hi, collisionBranch, ↓reduceIte, map_zero, Finset.sum_const_zero]
    · cases b <;> simp only [Fintype.sum_bool, collisionBranch, reduceCtorEq, ↓reduceIte,
        zero_add, add_zero]

/-- The branch cotangent sum equals the complete collection of separating
pointed splittings, at any number of old labels and before integration. -/
theorem branch_psi (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (n : ℕ) :
    P.psi 0 (Labels n) (stable n) (branch n true) +
      P.psi 0 (Labels n) (stable n) (branch n false) =
        ∑ i : Index n, (split n i).value F := by
  rw [branch_psi_single F B P K hK n true, branch_psi_single F B P K hK n false]
  simp only [branchDivisors, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases collisionBranch n i <;> simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero]

/-- Put the cut branches first and transport the old labels to a supplied marking set. -/
def toNormalization {S : Type} (n : ℕ) (e : Old n ≃ S) : Labels n ≃ Option (Option S) :=
  (layout n).symm.trans e.optionCongr.optionCongr

private theorem toNormalization_branch {S : Type} (n : ℕ) (e : Old n ≃ S) (b : Bool) :
    toNormalization n e (branch n b) = if b then none else some none := by
  cases b <;> simp only [toNormalization, branch, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl

/-- A splitting transported to the original labelling of a given ordered normalization. -/
def labelled {S : Type} (n : ℕ) (e : Old n ≃ S) (i : Index n) : Split (Option (Option S)) :=
  { split n i with labels := (split n i).labels.trans (toNormalization n e) }

private theorem labelled_side {S : Type} (n : ℕ) (e : Old n ≃ S) (i : Index n) (x : Labels n) :
    (labelled n e i).side (toNormalization n e x) = (split n i).side x := by
  change ((split n i).labels.symm
    ((toNormalization n e).symm ((toNormalization n e) x))).isRight = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The right and left ordered branches lie on different vertices after returning
to the original labels. -/
theorem labelled_branches {S : Type} (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    (labelled n e i).side none ≠ (labelled n e i).side (some none) := by
  change (labelled n e i).side (if true then none else some none) ≠
    (labelled n e i).side (if false then none else some none)
  rw [← toNormalization_branch n e true, ← toNormalization_branch n e false,
    labelled_side, labelled_side]
  exact branches_opposite n i

private theorem labelled_assignment {S : Type} (n : ℕ) (e : Old n ≃ S) (i : Index n) (x : Old n) :
    ((labelled n e i).side (some (some (e x))) == (labelled n e i).side none) =
      assignment n i x := by
  have hx : toNormalization n e (layout n (some (some x))) = some (some (e x)) := by
    simp only [toNormalization, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hb : toNormalization n e (branch n true) = none := toNormalization_branch n e true
  rw [← hx, ← hb, labelled_side, labelled_side]
  rfl

/-- The type of presentation has a unique member for every prescribed proper
partition of the producer's original markings between the ordered branches. -/
theorem labelled_partition_unique {S : Type} (n : ℕ) (e : Old n ≃ S) (f : S → Bool)
    (hf : Function.Surjective f) :
    ∃! i : Index n, ∀ x, ((labelled n e i).side (some (some x)) == (labelled n e i).side none)
      = f x := by
  obtain ⟨i,hi,uniq⟩ := partition_unique n (f ∘ e) (hf.comp e.surjective)
  refine ⟨i, ?_, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact (labelled_assignment n e i x).trans (congrFun hi x)
  · intro j hj
    apply uniq j
    funext x
    exact (labelled_assignment n e j x).symm.trans (hj (e x))

/-- The bridge in the formal stable-graph module for a split normalization. -/
def Split.expression {U : Type} [Fintype U] (q : Split U) : GluingExpression 0 U :=
  (GiventalNodeFactorization.bridge q.hl q.hr).relabel q.labels

private theorem leg_vertex {U : Type} [Fintype U] (q : Split U) (u : U) :
    q.expression.graph.graph.legVertex u = (if q.side u then 1 else 0 : Fin 2) := by
  change (GiventalNodeFactorization.bridge q.hl q.hr).graph.graph.legVertex (q.labels.symm u) =
    (if (q.labels.symm u).isRight then 1 else 0 : Fin 2)
  cases q.labels.symm u <;> rfl

private theorem same_vertex {U : Type} [Fintype U] (q : Split U) (u v : U) :
    (q.expression.graph.graph.legVertex u = q.expression.graph.graph.legVertex v) ↔
      q.side u = q.side v := by
  rw [leg_vertex, leg_vertex]
  have bit (a b : Bool) :
      ((if a then 1 else 0 : Fin 2) = (if b then 1 else 0)) ↔ a = b := by
    revert a b
    decide
  exact bit _ _

/-- The stable-graph quotient retains every distinct labelled transverse term. -/
theorem stratum_injective {S : Type} [Fintype S] (n : ℕ) (e : Old n ≃ S) :
    Function.Injective (fun i : Index n ↦ (labelled n e i).expression.stratum) := by
  intro i j eq
  let q := labelled n e i
  let r := labelled n e j
  have hiso : q.expression.graph.Isomorphic r.expression.graph := Quotient.exact eq
  obtain ⟨φ⟩ := hiso
  apply assignment_injective n
  funext x
  rw [← labelled_assignment n e i x, ← labelled_assignment n e j x]
  change (q.side _ == q.side _) = (r.side _ == r.side _)
  let u := some (some (e x))
  have same : (q.side u = q.side none) ↔ (r.side u = r.side none) := by
    rw [← same_vertex, ← same_vertex, ← φ.graphIso.legVertex_comm u,
      ← φ.graphIso.legVertex_comm none]
    exact φ.graphIso.vertexEquiv.injective.eq_iff.symm
  change (q.side u == q.side none) = (r.side u == r.side none)
  have bit (a b c d : Bool) : ((a = b) ↔ (c = d)) → (a == b) = (c == d) := by
    revert a b c d
    decide
  exact bit _ _ _ _ same

/-- Gluing the branch pair on a transverse split gives two distinct edges between
the two rational vertices. The added edge goes between opposite components. -/
theorem parallel_edges {S : Type} [Fintype S] (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    let q := labelled n e i
    let G := q.expression.nonseparating.graph.graph
    G.edgeCount = 2 ∧ G.vertexCount = 2 ∧
      ∀ k : Fin G.edgeCount, G.endpoint k 0 ≠ G.endpoint k 1 := by
  let q := labelled n e i
  refine ⟨rfl, rfl, ?_⟩
  change ∀ k : Fin (q.expression.graph.graph.edgeCount + 1),
    q.expression.graph.graph.nonseparating.endpoint k 0 ≠
    q.expression.graph.graph.nonseparating.endpoint k 1
  intro k
  refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · rw [StableGraphCode.nonseparating_endpoint_last_zero,
      StableGraphCode.nonseparating_endpoint_last_one]
    exact fun eq ↦ labelled_branches n e i ((same_vertex q _ _).mp eq)
  · rw [StableGraphCode.nonseparating_endpoint_castSucc,
      StableGraphCode.nonseparating_endpoint_castSucc]
    have k₀ : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [k₀]
    exact (show (0 : Fin 2) ≠ 1 by decide)

/-- One ordered branch in the labelling supplied by the imported packet. Its raw
sum uses coefficient one on each of the selected opposite-branch splits. -/
theorem labelled_psi_single {S : Type} [Fintype S] (h : StableArity 1 S)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S) (b : Bool) :
    P.psi 0 (Option (Option S)) (StableArity.double_option_iff.mpr h)
      (if b then none else some none) = ∑ i ∈ branchDivisors n b, (labelled n e i).value F := by
  have eq := congrArg (C.rename 0 _ _ (stable n) (StableArity.double_option_iff.mpr h)
    (toNormalization n e)) (branch_psi_single F B P K hK n b)
  rw [P.rename_psi, toNormalization_branch, map_sum] at eq
  exact eq.trans (Finset.sum_congr rfl fun _ _ ↦ rename_divisor F _ _ _ _ _ _)

/-- The branch cotangent sum in the producer's original normalization labels. -/
theorem labelled_psi {S : Type} [Fintype S] (h : StableArity 1 S)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S) :
    let sn := StableArity.double_option_iff.mpr h
    P.psi 0 (Option (Option S)) sn none + P.psi 0 (Option (Option S)) sn (some none) =
      ∑ i : Index n, (labelled n e i).value F := by
  have he := congrArg (C.rename 0 _ _ (stable n) (StableArity.double_option_iff.mpr h)
    (toNormalization n e)) (branch_psi F B P K hK n)
  simp only [map_add, P.rename_psi, toNormalization_branch, if_true, reduceCtorEq, if_false,
    map_sum] at he
  apply he.trans
  apply Finset.sum_congr rfl
  intro i _
  exact rename_divisor F _ _ _ _ _ _

/-- Each transverse splitting has the two orders for the branches of the
second node, and the shared component has the identity and exchange orders.
Twice the signed normal class and twice every transverse raw divisor give
the self-pullback of the unnormalized genus-one gluing pushforward. -/
theorem raw_self_pullback {S : Type} [Fintype S] (h : StableArity 1 S)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S) :
    let sn := StableArity.double_option_iff.mpr h
    C.nonseparating 0 S h (N.push 0 S h 1) =
      -(2 • (P.psi 0 _ sn none + P.psi 0 _ sn (some none))) +
        ∑ i : Index n, 2 • (labelled n e i).value F := by
  dsimp only
  rw [GiventalNonseparatingDivisors.elliptic_irreducible B h, labelled_psi F h B P K hK n e,
    ← Finset.smul_sum, neg_add_cancel]

/-- Keep the identity and exchanged order of the two identified flags separate.
Each has the same signed cotangent sum for a shared edge. Each transverse
parallel graph occurs once for each ordering of the second edge's flags. -/
theorem ordered_self_pullback {S : Type} [Fintype S] (h : StableArity 1 S)
    (B : GluingForgetfulCompatibility F N) (P : PsiClasses C) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S) :
    let sn := StableArity.double_option_iff.mpr h
    let ψ := ![P.psi 0 _ sn none, P.psi 0 _ sn (some none)]
    C.nonseparating 0 S h (N.push 0 S h 1) =
      (∑ σ : Equiv.Perm (Fin 2), -(∑ j, ψ (σ j))) +
        ∑ i : Index n, ∑ _ : Equiv.Perm (Fin 2), (labelled n e i).value F := by
  dsimp only
  rw [raw_self_pullback F h B P K hK n e]
  simp only [Equiv.sum_comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_neg]
  rfl

/-- Every stable genus-one marking type admits one of these enumerations. -/
def numbering {S : Type} [Fintype S] (h : StableArity 1 S) : Old (Fintype.card S - 1) ≃ S :=
  (ExtraMarkings.finEquiv (Fintype.card S - 1) 1).trans
    (Fintype.equivFinOfCardEq (show Fintype.card S = 1 + (Fintype.card S - 1) by
      unfold StableArity at h
      omega)).symm

end AxiomaticGW.GKM.GiventalEllipticSelfPullback

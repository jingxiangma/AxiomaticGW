/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticSelfPullback
public import AxiomaticGW.GKM.GiventalEllipticTwoCoefficients
public import AxiomaticGW.GKM.GiventalGraphNode

/-! # Contraction of opposite-branch divisors on the rational normalization

Inserting the same idempotent at both node markings fixes the vertex colour on
each side of an opposite-branch split. All the resulting bridge coefficients
are equal, independently of the placement of the old markings. The diagonal
symplectic edge identity makes their common value the negative of the
flag-cotangent coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleContraction
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalGraphAction GiventalGraphNode GiventalUnitBoundary GiventalNodeFactorization
open GiventalEllipticSelfPullback
variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
  [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
  {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
  {T : ℕ → I → NovikovSeries D K} {S : Type} [Fintype S]
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Idempotent insertions at the two labelled node flags, with all old inputs retained. -/
abbrev inputs (i : I) (a : S → I → NovikovSeries D K) :=
  nodeInputs a (Pi.single i 1) (Pi.single i 1)

/-- The common coefficient of the two degree-one cotangent insertions at the node. -/
def flagWeight (c : Certified D E N g h R T) (i : I) (a : S → I → NovikovSeries D K) :=
  (factors c).vertex i 0 0 * (factors c).leg 1 i (Pi.single i 1) *
    ∏ s, (factors c).leg 0 i (a s)

private theorem leg_id (c : Certified D E N g h R T) (i j : I) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

/-- The two branch cotangent coefficients at arbitrary arity agree. -/
theorem flag_coefficient [DecidableEq S] (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity 0 (Option (Option S))) (b : Bool) (i : I) (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient
      (oneVertex 0 _ st 0 (Pi.single (if b then none else some none) 1))
      (inputs i a) = flagWeight c i a := by
  classical
  rw [corolla_coefficient]
  · cases b <;>
      simp only [flagWeight, inputs, nodeInputs, Bool.false_eq_true, Option.some.injEq,
        Fintype.prod_option, Pi.single_apply, reduceCtorEq, ↓reduceIte, leg_id, ite_mul, mul_ite,
        one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, mul_assoc]
  · simpa [kappaDegree, Pi.single_apply] using hn

omit [Fintype S] in
private theorem anchors (q : Split (Option (Option S))) (h : q.side none ≠ q.side (some none)) :
    (∃ x : q.left, q.labels (.inl x) = none ∨ q.labels (.inl x) = some none) ∧
      (∃ y : q.right, q.labels (.inr y) = none ∨ q.labels (.inr y) = some none) := by
  have a := q.labels.apply_symm_apply none
  have b := q.labels.apply_symm_apply (some none)
  change (q.labels.symm none).isRight ≠ (q.labels.symm (some none)).isRight at h
  generalize q.labels.symm none = x₀ at a h
  generalize q.labels.symm (some none) = x₁ at b h
  cases x₀ with
  | inl x =>
    cases x₁ with
    | inl y => exact (h rfl).elim
    | inr y => exact ⟨⟨x,Or.inl a⟩,⟨y,Or.inr b⟩⟩
  | inr y =>
    cases x₁ with
    | inl x => exact ⟨⟨x,Or.inr b⟩,⟨y,Or.inl a⟩⟩
    | inr x => exact (h rfl).elim

/-- For an opposite-branch split each colour sum on either side collapses to
the same idempotent. The old insertions contribute their ordinary product. -/
theorem split_coefficient (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (q : Split (Option (Option S))) (hq : q.side none ≠ q.side (some none)) (i : I)
    (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient q.expression.stratum (inputs i a) =
      (factors c).edge 0 0 i i * (factors c).vertex i 0 0 ^ 2 *
        ∏ s, (factors c).leg 0 i (a s) := by
  classical
  let J := factors c
  obtain ⟨left,right⟩ := anchors q hq
  have lpos : Fintype.card q.left ≠ 0 := by
    obtain ⟨x,_⟩ := left
    exact (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  let weight (j : I) (u : Option (Option S)) := J.leg 0 j (inputs i a u)
  have vanish {U : Type} [Fintype U] (f : U → Option (Option S))
      (ex : ∃ x, f x = none ∨ f x = some none) (j : I) (ne : j ≠ i) :
      (∏ x, weight j (f x)) = 0 := by
    obtain ⟨x,hx⟩ := ex
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rcases hx with h | h <;> rw [h] <;>
      exact (leg_id c i j).trans (if_neg ne)
  let l (j : I) := ∏ x : q.left, weight j (q.labels (.inl x))
  let r (j : I) := ∏ x : q.right, weight j (q.labels (.inr x))
  have all : l i * r i = ∏ s, J.leg 0 i (a s) := by
    calc l i * r i = ∏ z : q.left ⊕ q.right, weight i (q.labels z) :=
              (Fintype.prod_sum_type (fun z ↦ weight i (q.labels z))).symm
         _ = ∏ u, weight i u := q.labels.prod_comp _
         _ = _ := by
           simp only [Fintype.prod_option, weight, inputs, nodeInputs, J, leg_id, if_true, one_mul]
  change J.stratumCoefficient ((bridge q.hl q.hr).relabel q.labels).stratum (inputs i a) = _
  rw [GluingExpression.stratum_relabel, Factors.stratumCoefficient_relabel,
    bridge_coefficient _ hn, bridge_automorphisms, if_neg (fun h ↦ lpos h.2.1)]
  simp only [Nat.cast_one, inv_one, map_one, one_mul]
  change (∑ j, ∑ k, J.edge 0 0 j k * (J.vertex j 0 0 * l j) *
    (J.vertex k 0 0 * r k)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← all]
      ring
    · intro k _ ne
      rw [show r k = 0 from vanish _ right k ne, mul_zero, mul_zero]
  · intro j _ ne
    simp only [show l j = 0 from vanish _ left j ne, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Each opposite-branch bridge has the negative of the flag weight in the moving
coefficient ring, before multiplication by the inverse metric or curve extraction. -/
theorem split_neg (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (q : Split (Option (Option S))) (hq : q.side none ≠ q.side (some none)) (i : I)
    (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient q.expression.stratum (inputs i a) = -flagWeight c i a := by
  rw [split_coefficient c hn q hq i a, flagWeight]
  have hc := rational_tail_cancellation c i (Pi.single i 1)
  simp only [leg_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
  linear_combination ((factors c).vertex i 0 0 * ∏ s, (factors c).leg 0 i (a s)) * hc

/-- The old-marking partition index changes the divisor, while the coefficient
on the diagonal colour depends only on the product over all old legs. -/
theorem labelled_coefficient (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (n : ℕ) (e : Old n ≃ S) (k : Index n) (i : I) (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (labelled n e k).expression.stratum (inputs i a) =
      -flagWeight c i a := split_neg c hn _ (labelled_branches n e k) i a

variable {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
  {J : StableCurveIntegration C} {F : SeparatingPushforward C J} {M : NonseparatingPushforward C J}

/-- A fixed colour contributes zero to the sum of realized node-psi classes and
realized opposite-branch divisors, after weighting and coefficient extraction. -/
theorem cancel_color [DecidableEq S] (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity 1 S) (sq : GluingForgetfulCompatibility F M)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (tail : PsiBoundaryExpansion.TailCompatible Kψ F M)
    (n : ℕ) (e : Old n ≃ S) (out : Coefficients D K E →+ L) (i : I)
    (a : S → I → NovikovSeries D K) :
    let sn := StableArity.double_option_iff.mpr st
    let coeff (i : I) (x : TautologicalStratum 0 (Option (Option S))) :=
      out (project D E (h i) * (factors c).stratumCoefficient x (inputs i a))
    (∑ b : Bool, let u : Option (Option S) := if b then none else some none
          coeff i (oneVertex 0 _ sn 0 (Pi.single u 1)) • P.psi 0 _ sn u) +
      ∑ k : Index n,
        coeff i (labelled n e k).expression.stratum • (labelled n e k).value F = 0 := by
  classical
  dsimp only
  have hnw : out (project D E (h i) * -flagWeight c i a) =
      -out (project D E (h i) * flagWeight c i a) :=
    (congrArg out (mul_neg (project D E (h i)) (flagWeight c i a))).trans (out.map_neg _)
  simp only [flag_coefficient c hn, labelled_coefficient c hn n e _ i a, hnw, neg_smul]
  rw [Finset.sum_neg_distrib]
  simp only [← Finset.smul_sum]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [labelled_psi F st sq P Kψ tail n e, add_neg_cancel]

/-- Contracted node cotangents and precisely the geometric channels separating
the branches cancel in cohomology in every stable elliptic arity. The moving
inverse metric multiplies inside the arbitrary additive coefficient extraction. -/
theorem cancel [DecidableEq S] (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity 1 S) (sq : GluingForgetfulCompatibility F M)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (tail : PsiBoundaryExpansion.TailCompatible Kψ F M)
    (n : ℕ) (e : Old n ≃ S) (out : Coefficients D K E →+ L) (a : S → I → NovikovSeries D K) :
    let sn := StableArity.double_option_iff.mpr st
    let coeff (i : I) (x : TautologicalStratum 0 (Option (Option S))) :=
      out (project D E (h i) * (factors c).stratumCoefficient x (inputs i a))
    ∑ i, ((∑ b : Bool, let u : Option (Option S) := if b then none else some none
          coeff i (oneVertex 0 _ sn 0 (Pi.single u 1)) • P.psi 0 _ sn u) +
      ∑ k : Index n,
        coeff i (labelled n e k).expression.stratum • (labelled n e k).value F) = 0 := by
  classical
  exact Finset.sum_eq_zero fun i _ ↦ cancel_color c hn st sq P Kψ tail n e out i a

end AxiomaticGW.GKM.GiventalEllipticHandleContraction

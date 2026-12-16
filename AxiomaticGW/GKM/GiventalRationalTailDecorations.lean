/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailKappa
public import AxiomaticGW.GKM.GiventalTranslatedVertexEvaluation
public import AxiomaticGW.Tautological.DecoratedGluingRealization

/-! # Decorated self-intersections of rational-tail graph terms

The rational vertex carries independently chosen powers of the cotangents at
all of its flags, including the attaching node, and of every positive kappa
class. The main vertex may carry any cohomology class. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailDecorations
open PsiBoundaryExpansion GiventalRationalBoundaryLifts
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (B : GluingForgetfulCompatibility F N)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    {g : ℕ} {T S : Type} [Fintype T] [Fintype S]

/-- Evaluate the rational vertex's distinct labelled cotangents and positive kappa indices. -/
def evaluate (k : StableArity 0 (Option T)) :
    MvPolynomial (Option T ⊕ ℕ+) K →ₐ[K] C.H 0 (Option T) :=
  MvPolynomial.aeval (Sum.elim (P.psi 0 _ k) (fun m : ℕ+ ↦ P.kappa U 0 _ k m.val))

include F B Q Kψ hK H in
/-- All supported generators on the rational tail extend simultaneously. The
lift of its attaching cotangent uses the actual signed normal class.
Subtracting the lifted main kappa isolates each independent tail kappa. -/
theorem extension (k : StableArity 0 (Option T)) (s : StableArity g (Option S)) :
    ∃ f : MvPolynomial (Option T ⊕ ℕ+) K →ₐ[K] C.H (0 + g) (T ⊕ S), ∀ w,
      C.separating 0 g T S k s (f w) = evaluate U P k w ⊗ₜ[K] (1 : C.H g (Option S)) := by
  obtain ⟨main, hm⟩ := main_extension H k s
  let pull := C.separating 0 g T S k s
  let inc : C.H 0 (Option T) →ₐ[K] (C.H 0 (Option T) ⊗[K] C.H g (Option S)) :=
    Algebra.TensorProduct.includeLeft
  let lift : (Option T ⊕ ℕ+) → C.H (0 + g) (T ⊕ S)
    | .inl none => -(F.push 0 g T S k s (1 ⊗ₜ[K] 1)) - main (P.psi g _ s none)
    | .inl (some t) => P.psi (0 + g) _ (k.separating s) (.inl t)
    | .inr m => P.kappa U (0 + g) _ (k.separating s) m.val - main (P.kappa U g _ s m.val)
  have eq : pull.comp (MvPolynomial.aeval lift) = inc.comp (evaluate U P k) := by
    apply MvPolynomial.algHom_ext
    rintro ((_ | t) | m)
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, evaluate, Sum.elim_inl,
        lift, pull, map_sub, map_neg, GiventalRationalTailNormal.self_pullback F P B Kψ hK H,
        hm, neg_neg, add_sub_cancel_right, inc, Algebra.TensorProduct.includeLeft_apply]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, evaluate, Sum.elim_inl,
        lift, pull, inc, Algebra.TensorProduct.includeLeft_apply, P.separating_psi_left]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, evaluate, Sum.elim_inr,
        pull, lift, map_sub, GiventalRationalTailKappa.pullback U P Q Kψ hK H k s m.val m.2,
        hm, add_sub_cancel_right, inc, Algebra.TensorProduct.includeLeft_apply]
  exact ⟨MvPolynomial.aeval lift, fun w ↦ DFunLike.congr_fun eq w⟩

include F B Q Kψ hK H in
/-- The raw boundary pulls its own decorated pushforward back to the signed
normal times the two original independently decorated vertex classes. -/
theorem self_pullback (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (w : MvPolynomial (Option T ⊕ ℕ+) K) (a : C.H g (Option S)) :
    C.separating 0 g T S k s (F.push 0 g T S k s (evaluate U P k w ⊗ₜ[K] a)) =
      -(P.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.psi g _ s none) * (evaluate U P k w ⊗ₜ[K] a) := by
  obtain ⟨f, hf⟩ := extension U F P B Q Kψ hK H k s
  obtain ⟨main, hm⟩ := main_extension H k s
  apply self_of_mem F P B Kψ hK H
  refine ⟨f w * main a, ?_⟩
  change C.separating 0 g T S k s (f w * main a) = _
  rw [map_mul, hf, hm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Formal monomial with all labelled powers, including the attaching flag at `none`. -/
def cotangents (K : Type*) [CommRing K] (q : Option T → ℕ) :
    MvPolynomial (Option T ⊕ ℕ+) K :=
  ∏ t, MvPolynomial.X (.inl t) ^ q t

theorem evaluate_cotangents (k : StableArity 0 (Option T)) (q : Option T → ℕ) :
    evaluate U P k (cotangents K q) = P.monomial 0 _ k q := by
  simp only [evaluate, cotangents, map_prod, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
    PsiClasses.monomial]

/-- Exact packet order required to include a bridge decorated only by cotangents.
The sum counts the powers at both attaching flags as well as every old marking. -/
theorem bridge_codimension {h : ℕ} (k : StableArity h (Option T)) (s : StableArity g (Option S))
    (q : Option T → ℕ) (p : Option S → ℕ) :
    ((GiventalNodeFactorization.bridge k s).decoratedStratum (q, p)).codimension =
      (∑ t, q t) + (∑ a, p a) + 1 := by
  simp only [GiventalNodeFactorization.bridge, GluingExpression.decoratedStratum,
    TautologicalStratum.codimension_mk, GluingExpression.decoratedGraph,
    DecoratedStableGraph.separating_codimension, DecoratedStableGraph.oneVertex_codimension,
    Finsupp.sum_zero_index, zero_add]

include F B Q Kψ hK H in
/-- Self-pullback of the original decorated GKM stratum with its submitted
automorphism-normalized coefficient. Both flags of the glued edge retain their powers. -/
theorem bridge_term {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {n : ℕ}
    (J : GiventalGraphAction.Factors n A ι W) (out : A → K) (a : T ⊕ S → W)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (q : Option T → ℕ) (p : Option S → ℕ)
    (hc : (GiventalNodeFactorization.bridge k s).Compatible Z F N)
    (hp : (GiventalNodeFactorization.bridge k s).CotangentCompatible Z P) :
    let top := (GiventalNodeFactorization.bridge k s).decoratedStratum (q, p)
    let w := out (J.stratumCoefficient top a)
    C.separating 0 g T S k s (w • (Z (0 + g) (T ⊕ S)).map (StrataModule.basis top)) =
      w • (-(P.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.psi g _ s none) *
          (P.monomial 0 _ k q ⊗ₜ[K] P.monomial g _ s p)) := by
  dsimp only
  rw [map_smul, GluingExpression.map_decoratedStratum_eq_classValue Z F N P _ _ hc hp]
  apply congrArg (_ • ·)
  change C.separating 0 g T S k s (F.push 0 g T S k s
    (P.monomial 0 _ k q ⊗ₜ[K] P.monomial g _ s p)) = _
  simpa only [evaluate_cotangents] using
    self_pullback U F P B Q Kψ hK H k s (cotangents K q) (P.monomial g _ s p)

end AxiomaticGW.GKM.GiventalRationalTailDecorations

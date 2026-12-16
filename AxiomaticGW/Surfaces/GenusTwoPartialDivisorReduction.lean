/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.GenusTwoDivisorPairReduction
public import AxiomaticGW.Surfaces.ExceptionalEvaluationSupport

/-! # Divisor reduction from partially certified geometric singletons

The two divisor terms only query their singleton if the corresponding coefficient is nonzero.
This lets exceptional point support supply the lowered cup term even when the curve term's
singleton has no independently computed value.
-/

@[expose] public section
namespace AxiomaticGW.SurfaceGenusTwo
variable {X : SurfaceTarget} {C : StableCurveCohomology ℚ}
    {Omega : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Omega} {I : StableCurveIntegration C}
    {F : ForgetfulPushforward C I} {A : GWDivisorAxiom Omega F} {L : DescendantDivisorLaw M I A}

/-- A successful two-term divisor reduction computes the geometric descendant when each
singleton returned by the partial evaluator is geometrically certified. -/
theorem divisorPair_checkedEval_of_partial (U : UnstableDescendantConventions M I)
    (T : SurfaceTheoryIdentification X Omega)
    (laws : DescendantStringDilatonLaws M I) (H : FullDescendantDivisorLaw U L)
    (hpair : T.DivisorPairingCompatible A) (one : SurfaceQuery X → Option ℚ)
    (hs : ∀ (beta : X.Curve) (s : SurfaceInsertion X) (a : ℚ),
      one ⟨2, beta, [s]⟩ = some a → (SurfaceQuery.mk 2 beta [s]).checkedEval U = some a)
    (q : SurfaceQuery X) {v : ℚ}
    (hv : divisorPairValueWith? one q = some v) :
    q.checkedEval U = some v := by
  let actual (r : SurfaceQuery X) := some (r.eval U)
  have term {beta : X.Curve} {s : SurfaceInsertion X} {c x : ℚ}
      (ht : weightedSingleton? one c beta s = some x) :
      weightedSingleton? actual c beta s = some x := by
    by_cases hc : c = 0
    · simpa only [weightedSingleton?, if_pos hc] using ht
    · simp only [weightedSingleton?, if_neg hc, Option.map_eq_some_iff] at ht ⊢
      obtain ⟨a, ha, heq⟩ := ht
      refine ⟨a, ?_, heq⟩
      have h := hs beta s a ha
      rwa [SurfaceQuery.checkedEval_of_geometricDomain U _ (Or.inr (by
        change StableArity 2 (Fin 1); simp only [StableArity, Fintype.card_fin]; decide))] at h
  apply (divisorPair_checkedEval_of_identification U T laws H hpair actual (fun _ _ ↦ rfl) q ?_).2
  cases hd : divisorPairReduction? q with
  | none => simp only [divisorPairValueWith?, hd, reduceCtorEq] at hv
  | some p =>
    obtain ⟨d, s⟩ := p
    simp only [divisorPairValueWith?, hd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨a, ha, b, hb, heq⟩ := hv
    exact ⟨a, term ha, b, term hb, heq⟩

/-- Evaluate the required divisor singletons using point support on the exceptional image. -/
def exceptionalDivisorPair? (q : SurfaceQuery X) : Option ℚ :=
  divisorPairValueWith? exceptionalPointQueryValue? q

/-- The ordinary descendant of a recognized pair under the original divisor law and
exceptional point support. -/
theorem exceptionalDivisorPair?_checkedEval (U : UnstableDescendantConventions M I)
    (T : SurfaceTheoryIdentification X Omega) (laws : DescendantStringDilatonLaws M I)
    (H : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible A)
    (G : StableMapIntersection U) (hG : ExceptionalPointSupport G)
    (q : SurfaceQuery X) {v : ℚ} (h : exceptionalDivisorPair? q = some v) :
    q.checkedEval U = some v :=
  divisorPair_checkedEval_of_partial U T laws H hpair exceptionalPointQueryValue?
    (fun _ _ _ hs ↦ exceptionalPointQueryValue?_sound G hG _ _ hs) q h

end AxiomaticGW.SurfaceGenusTwo

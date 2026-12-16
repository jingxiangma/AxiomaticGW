/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDecoratedLoopPartitions
public import AxiomaticGW.GKM.GiventalEllipticHandleComparison
public import AxiomaticGW.GKM.GiventalEllipticNodeExcess
public import AxiomaticGW.GKM.GiventalHandleCutReglue

/-! # Realization of the ordered elliptic loop cut with one internal cotangent

The finite marked refinement computation specializes to rational cotangent
intersections for arbitrary old labels, either orientation of the input loop,
and every exterior cotangent monomial on its normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticNodeRealization

open GiventalEllipticSelfPullback GiventalEllipticNodeExcess GiventalHandleDecoratedLoop
open GiventalEllipticDecoratedLoopPartitions GiventalHandleCutInjective
open GiventalRefinementOrbits GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization PointTarget PsiBoundaryExpansion
open scoped TensorProduct

attribute [local instance] strataRealizationModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    {S V : Type} [Fintype S] [Fintype V]

/-- Summing the two labelled branch decorations gives the pushforward of one
cotangent on each side of the retained node, taken in turn. -/
theorem realize_nodeStratum (q : Split V) (hq : q.expression.Compatible Z F N)
    (hp : q.expression.CotangentCompatible Z P) :
    (∑ d : Fin 2, (Z 0 V).map (StrataModule.basis (nodeStratum q d))) = splitTerm F P q := by
  simp only [Fin.sum_univ_two, nodeStratum,
    GluingExpression.map_decoratedStratum_eq_classValue Z F N P _ _ hq hp]
  simp only [Split.expression, bridge, GluingExpression.decoratedClassValue, splitTerm,
    PsiClasses.monomial, Fintype.prod_option, Option.elim'_none, Option.elim'_some,
    if_true, Fin.zero_ne_one, one_ne_zero, if_false, pow_zero, pow_one,
    Finset.prod_const_one, mul_one, map_add]

variable (s : StableArity 1 S)
    (hp : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (b : Fin 2) (n : ℕ) (e : Old n ≃ S)
    (hc : ∀ i, (labelled n e i).expression.Compatible Z F N)
    (hd : ∀ i, (labelled n e i).expression.CotangentCompatible Z P)

include hp h₁ hc hd in
/-- Realization of the complete formal ordered cut gives the signed branch
square and both attaching cotangents on every labelled transverse divisor. -/
theorem realize_raw_labelled :
    realize (Z 0 _) (extend R (rawBasis (TautologicalStratum.mk (source s b)
      (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus) (.handle s))) =
      value F P s n e := by
  have add (f k : MarkedClass S →₀ ℚ) : extend R (f + k) = extend R f + extend R k :=
    Finsupp.mapRange_add (map_add (algebraMap ℚ R)) f k
  rw [raw_labelled s b n e, add, map_add, GiventalHandleDecoratedLoop.realize_normal s _ P hp h₁,
    realize_extend, GiventalEllipticNodeExcess.value]
  simp only [map_sum, cut_single, cut_reglue, Option.elim_some, one_smul, add_right_inj]
  exact Finset.sum_congr rfl fun i _ ↦ realize_nodeStratum F N P Z _ (hc i) (hd i)

include hp h₁ hc hd in
/-- Every labelled exterior cotangent test of the formal handle pullback
evaluates to the explicit signed sum of factorial ratios. -/
theorem integrate_raw_labelled (G : GenusZeroPsiFormula P I) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr s
    I.integrate 0 _ sn (realize (Z 0 _) (extend R (rawBasis (TautologicalStratum.mk (source s b)
      (loop sn).graph_totalGenus) (.handle s))) * P.monomial 0 _ sn d) =
      algebraMap ℚ R (pairing n e d) := by
  dsimp only
  rw [realize_raw_labelled F N P Z s hp h₁ b n e hc hd, integrate_value F P G]

include hp h₁ hc hd in
/-- The universal curve and the three-point volume supply the genus-zero
multinomial formula needed to evaluate every test of the formal pullback. -/
theorem integrate_raw_labelled_of_geometry (U : ForgetfulPushforward C I) (K : PsiForgetFormula P)
    (hK : TailCompatible K F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr s
    I.integrate 0 _ sn (realize (Z 0 _) (extend R (rawBasis (TautologicalStratum.mk (source s b)
      (loop sn).graph_totalGenus) (.handle s))) * P.monomial 0 _ sn d) =
      algebraMap ℚ R (pairing n e d) :=
  integrate_raw_labelled F N P Z s hp h₁ b n e hc hd
    (genusZeroPsiFormula_of_geometry_over U F N P K hK H vol) d

end AxiomaticGW.GKM.GiventalEllipticNodeRealization

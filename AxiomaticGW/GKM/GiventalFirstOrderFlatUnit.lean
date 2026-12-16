/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnitFibres
public import AxiomaticGW.GKM.GiventalRelabelDivisorUnit

/-! # The flat unit of the first-order moving graph class

The κ₁ and labelled cotangent terms supply the collision strata. Each other
marked nodal stratum lies over a unique stable one-node orbit. Summing the
geometric unit formula over these disjoint fibres gives the equality of classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit

open GiventalGraphAction GiventalNovikovJet GiventalNovikovEdge
open GiventalNovikovGraphAction GiventalNodeFactorization
open PsiBoundaryExpansion TautologicalStratum

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {J : StableCurveIntegration C} (U : ForgetfulPushforward C J) (F : SeparatingPushforward C J)
    (NS : NonseparatingPushforward C J) (P : PsiClasses C)
    (Z : ∀ g V, [Fintype V] → StrataRealization C g V)

/-- Primitive geometric inputs on the smooth generators and the bare one-node strata
at the specified genus, for every finite set of external labels. -/
structure FirstOrderUnitRealization (d : ℕ) where
  gluing : GluingForgetfulCompatibility F NS
  square : ForgetfulSquareCompatibility U F
  forgetPsi : PsiForgetFormula P
  tailPsi : TailCompatible forgetPsi F NS
  tailForget : TailForgetCompatible C
  kappa : ∀ (V : Type) [Fintype V] (s : StableArity d V),
    (Z d V).KappaForgetfulCompatible (Z d (Option V)) U s 1
  legPsi : ∀ (V : Type) [Fintype V] (s : StableArity d V), (Z d V).LegPsiCompatible P s
  fundamental : ∀ (V : Type) [Fintype V] (s : StableArity d V),
    (Z d V).map (StrataModule.basis (fundamental d V s)) = 1
  oneEdge : ∀ {V : Type} [Fintype V] (x : GluingExpression d V),
    x.stratum.edgeCount = 1 → x.Compatible Z F NS

variable {d : ℕ} (geom : FirstOrderUnitRealization U F NS P Z d)
    {B ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
    {D : EffectiveCurveMonoid B} {E : ℕ} {m v : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E 1 m v R T) (out : Coefficients D K E →+ K)
    {S : Type} [Fintype S] (st : StableArity d S)
    (a : S → ι → NovikovSeries D K)

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include geom in
private theorem forget_chart (x : NodeChart d S) :
    C.forget d S st (out ((factors c).stratumCoefficient x.stratum a) •
      (Z d S).map (StrataModule.basis x.stratum)) =
    ∑ y ∈ x.placements, out ((factors c).stratumCoefficient y (fun t ↦ Option.elim t 1 a)) •
      (Z d (Option S)).map (StrataModule.basis y) := by
  classical
  cases x with
  | loop l h q =>
    subst d
    rw [NodeChart.placements, Finset.sum_singleton]
    change C.forget (l + 1) S st (out ((factors c).stratumCoefficient (loop h).stratum a) •
      (Z _ _).map (StrataModule.basis (loop h).stratum)) = _ •
      (Z _ _).map (StrataModule.basis (loop h.option).stratum)
    rw [GluingExpression.map_stratum_eq_classValue Z F NS _ (geom.oneEdge (loop h) rfl),
      GluingExpression.map_stratum_eq_classValue Z F NS _ (geom.oneEdge (loop h.option) rfl)]
    exact forget_loop F NS geom.gluing c le_rfl out h a
  | bridge l r e h k q =>
    subst d
    exact forget_bridge_relabel F NS geom.gluing c le_rfl out h k e a Z
      (geom.oneEdge ((bridge h k).relabel e) rfl) (geom.oneEdge (leftPlacement h k) rfl)
      (geom.oneEdge (rightPlacement h k) rfl)
      (geom.oneEdge ((leftPlacement h k).relabel e.optionCongr) rfl).2

include geom in
/-- Inserting the submitted idempotent unit pulls back the complete order-one
graph class at every stable genus and retained curve window. -/
theorem graphClass_unit :
    C.forget d S st ((factors c).graphClass out d (Z d S) a) =
      (factors c).graphClass out d (Z d (Option S)) (fun t ↦ Option.elim t 1 a) := by
  classical
  apply sub_eq_zero.mp
  rw [graphClass_unit_sub U P F NS geom.forgetPsi geom.tailPsi geom.tailForget geom.square
    c out st a Z geom.kappa geom.legPsi geom.fundamental
    (fun s ↦ geom.oneEdge (tailExpression d S st s) rfl)]
  classical
  apply sub_eq_zero.mpr
  unfold sector
  rw [map_sum]
  exact NodeChart.sum_fibres st _ _ (forget_chart U F NS P Z geom c out st a)

end AxiomaticGW.GKM.GiventalDivisorUnit

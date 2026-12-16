/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.GenusTwoMarkedPairLookup
public import AxiomaticGW.Surfaces.GenusTwoDegreeZeroDescendants
public import AxiomaticGW.Surfaces.PlaneGenusTwoInitialValues

/-! # Ordinary genus-two constant maps with two labelled basis insertions

String, dilaton and the primary divisor equation reduce every dimension-compatible pair
to one marking. The only dimension-compatible singleton powers are zero on a point, one on
a divisor, and two on the unit.
-/

@[expose] public section
namespace AxiomaticGW.SurfaceGenusTwo.ClassicalPair
variable {X : SurfaceTarget}

/-- The surviving ordinary one-marked value for each state. -/
def oneValue (X : SurfaceTarget) : SurfaceBasisLabel X → ℚ
  | .unit => 7 * (9 - (X.blowups : ℚ)) / 5760
  | .hyperplane => (SurfaceSeed.genusTwoHyperplane : SurfaceSeed X).value
  | .exceptional i => (SurfaceSeed.genusTwoExceptional i : SurfaceSeed X).value
  | .point => 0

/-- Class-zero ordinary two-marked descendant in the ordered basis frame. -/
def value (X : SurfaceTarget) (a b : SurfaceBasisLabel X) (p q : ℕ) : ℚ :=
  if a.codimension + p + b.codimension + q = 3 then
    (if min p q = 0 then 1 else 3) *
      (if a = .unit then oneValue X b else if b = .unit then oneValue X a else 0)
  else 0

/-- Original ordered surface query represented by the formula. -/
def query (a b : SurfaceBasisLabel X) (p q : ℕ) : SurfaceQuery X :=
  ⟨2, 0, [⟨a,p⟩, ⟨b,q⟩]⟩

private def one (s : SurfaceInsertion X) : ℚ :=
  if s.label.codimension + s.psi = 2 then oneValue X s.label else 0

private def lookup (r : SurfaceQuery X) : Option ℚ :=
  match r.insertions with | [s] => some (one s) | _ => none

private theorem dimension (a b : SurfaceBasisLabel X) (p q : ℕ) :
    (query a b p q).DimensionCompatible ↔ a.codimension + p + b.codimension + q = 3 := by
  change ((∑ i : Fin 2, ((([⟨a,p⟩, ⟨b,q⟩] : List (SurfaceInsertion X)).get i).label.codimension +
    (([⟨a,p⟩, ⟨b,q⟩] : List (SurfaceInsertion X)).get i).psi) : ℕ) : ℤ) = _ ↔ _
  rw [Fin.sum_univ_two]
  change ((a.codimension + p + (b.codimension + q) : ℕ) : ℤ) = X.c1Degree 0 + 2 - 1 + 2 ↔ _
  rw [map_zero]
  omega

private theorem table (X : SurfaceTarget) (a b : SurfaceBasisLabel X) (p q : Fin 4)
    (h : a.codimension + p.val + b.codimension + q.val = 3) :
    markedPairValueWith? lookup (query a b p.val q.val) = some (value X a b p.val q.val) := by
  revert a b p q
  cases X <;> decide +kernel

variable {C : StableCurveCohomology ℚ}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {I : StableCurveIntegration C}
    {F : ForgetfulPushforward C I} {A : GWDivisorAxiom Ω F} {L : DescendantDivisorLaw M I A}
    (U : UnstableDescendantConventions M I) (T : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M I) (H : FullDescendantDivisorLaw U L)
    (hpair : T.DivisorPairingCompatible A)

include T laws H hpair in
private theorem reduction_sound (r : SurfaceQuery X) (hz : r.beta = 0)
    (hone : ∀ s : SurfaceInsertion X, (⟨2, 0, [s]⟩ : SurfaceQuery X).eval U = one s)
    {v : ℚ} (hv : markedPairValueWith? lookup r = some v) : r.eval U = v := by
  cases hu : unitPairReduction? r with
  | some pair =>
    obtain ⟨rule, s⟩ := pair
    obtain ⟨last, hr⟩ := unitPairReduction?_sound r hu
    simp only [markedPairValueWith?, hu, lookup, Option.map_some, Option.some.injEq] at hv
    rw [hz] at hr
    rw [hr, rule.eval_pair U T.unit_eq laws, hone, hv]
  | none =>
    simp only [markedPairValueWith?, hu] at hv
    cases hd : divisorPairReduction? r with
    | none => simp only [divisorPairValueWith?, hd, reduceCtorEq] at hv
    | some pair =>
      obtain ⟨d, s⟩ := pair
      obtain ⟨hc, last, hr⟩ := divisorPairReduction?_sound r hd
      have he := divisorPairValueWith?_of_singletons lookup r d s (one s)
        (one (cupInsertion d s)) hd (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [he, Option.some.injEq] at hv
      rw [hz] at hv hr
      rw [hr, eval_divisorPair U T laws H hpair last 0 d hc s, hone, hone, hv]

include T laws H hpair in
/-- Original marked equations suffice to evaluate the pair from its dimension-compatible
singleton rows. All other one- and two-marked integrals vanish by the ordinary grading. -/
theorem eval_of_singletons
    (hbase : ∀ s : SurfaceInsertion X, s.label.codimension + s.psi = 2 →
      (⟨2, 0, [s]⟩ : SurfaceQuery X).eval U = oneValue X s.label)
    (a b : SurfaceBasisLabel X) (p q : ℕ) :
    (query a b p q).eval U = value X a b p q := by
  by_cases h : a.codimension + p + b.codimension + q = 3
  · apply reduction_sound U T laws H hpair _ rfl _ (table X a b ⟨p, by omega⟩ ⟨q, by omega⟩ h)
    intro s
    unfold one
    split_ifs with hs
    · exact hbase s hs
    · apply SurfaceQuery.eval_eq_zero_of_dimension_incompatible U T
      intro hd
      apply hs
      change ((∑ i : Fin 1, ((([s] : List _).get i).label.codimension +
        (([s] : List _).get i).psi) : ℕ) : ℤ) = _ at hd
      simp only [Fintype.sum_unique, List.get_eq_getElem, List.getElem_singleton,
        map_zero, List.length_cons, List.length_nil] at hd
      omega
  · rw [value, if_neg h]
    exact SurfaceQuery.eval_eq_zero_of_dimension_incompatible U T _ (mt (dimension a b p q).mp h)

/-- The original BP equation selecting the class-zero one-point primary on each surface. -/
def PointEquation : (Y : SurfaceTarget) → (SurfacePolynomialReduction.Variable Y → ℚ) → Prop
  | .plane, v => RationalTerms.eval v (BelorousskiPandharipande.planeShiftedTerms 0 1) = 0
  | .hirzebruchOne, v => SurfaceGenusTwoBlowupBoundary.InitialEquation .hirzebruchOne v
  | .blowupTwo, v => SurfaceGenusTwoBlowupBoundary.InitialEquation .blowupTwo v

private theorem unit_certificate (X : SurfaceTarget) :
    degreeZeroOnePointQueryValue? (⟨2, 0, [⟨.unit, 2⟩]⟩ : SurfaceQuery X) =
      some (oneValue X .unit) := by
  cases X <;> decide +kernel

include T laws H hpair in
/-- The ordinary reconstruction uses the original BP initial equation, the exceptional
point support on the one-point blowup, the original divisor seeds and the soundness
of the previously proved one-marked square reduction. There is no two-marked input. -/
theorem eval_from_initial_values (P : PsiClasses C) (V : StableMapIntersection U)
    (hV : X = .hirzebruchOne → ExceptionalPointSupport V)
    (heq : PointEquation X (SurfacePolynomialReduction.variableEval U P))
    (hH : (SurfaceSeed.genusTwoHyperplane : SurfaceSeed X).query.eval U = -1 / 960)
    (hE : ∀ i, (SurfaceSeed.genusTwoExceptional i : SurfaceSeed X).query.eval U = -1 / 2880)
    (square : ∀ (r : SurfaceQuery X) (v : ℚ), degreeZeroOnePointQueryValue? r = some v →
      r.checkedEval U = some v)
    (a b : SurfaceBasisLabel X) (p q : ℕ) :
    (query a b p q).eval U = value X a b p q := by
  apply eval_of_singletons U T laws H hpair _ a b p q
  rintro ⟨label, k⟩ hk
  cases label with
  | unit =>
    change 0 + k = 2 at hk
    obtain rfl : k = 2 := by omega
    have h := square _ _ (unit_certificate X)
    have hs : StableArity 2 (Fin 1) := GenusTwoPsiSquare.stableArity
    rw [SurfaceQuery.checkedEval_of_geometricDomain U _ (Or.inr hs), Option.some.injEq] at h
    exact h
  | hyperplane =>
    change 1 + k = 2 at hk
    obtain rfl : k = 1 := by omega
    exact hH
  | exceptional i =>
    change 1 + k = 2 at hk
    obtain rfl : k = 1 := by omega
    exact hE i
  | point =>
    change 2 + k = 2 at hk
    obtain rfl : k = 0 := by omega
    change (SurfaceQuery.points X 2 0 1).eval U = 0
    cases X with
    | plane =>
      have h₁ : BelorousskiPandharipande.planeCanonicalQueries 0 1 =
          (SurfaceSeed.genusTwoHyperplane : SurfaceSeed .plane).query := by decide +kernel
      have h₀ : BelorousskiPandharipande.planeCanonicalQueries 0 0 =
          SurfaceQuery.points .plane 2 0 1 := by decide +kernel
      have h := BelorousskiPandharipande.planeInitialPrimary_of_equation
        (SurfacePolynomialReduction.variableEval U P) heq (by
          simpa only [SurfacePolynomialReduction.variableEval, h₁] using hH)
      rw [BelorousskiPandharipande.planeShiftedConstant_initial, sub_self, zero_div] at h
      simpa only [SurfacePolynomialReduction.variableEval, h₀] using h
    | hirzebruchOne =>
      exact hirzebruchOne_zero_primary_of_equation U P V (hV rfl) (hE 0) heq
    | blowupTwo =>
      exact SurfaceGenusTwoBlowupBoundary.blowupTwo_zero_primary_of_equation U P hH hE heq

attribute [local instance] strataRealizationModule
open GenusTwoPsiSquare RelationCertificate

/-- Ordinary two-marked descendants from the geometric square reduction and the original
BP initial equation. The only genus-two numbers in the hypotheses are the marked divisor
seeds of the existing reconstruction. -/
theorem checkedEval_from_geometry {C : StableCurveCohomology ℚ}
    {Omega : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Omega} {I : StableCurveIntegration C}
    (U : UnstableDescendantConventions M I) (P : PsiClasses C)
    {G : StableMapIntersection U} {St : StableMapStabilization G}
    (RT : RationalTailIntersection G St P)
    (T : SurfaceTheoryIdentification X Omega) (laws : DescendantStringDilatonLaws M I)
    {Fdiv : ForgetfulPushforward C I} {A : GWDivisorAxiom Omega Fdiv}
    {L : DescendantDivisorLaw M I A} (H : FullDescendantDivisorLaw U L)
    (hpair : T.DivisorPairingCompatible A)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (J : GluingForgetfulCompatibility F N)
    (hWsource : ∀ i, (WDVV.expression i).Compatible Z F N)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (pW : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hpW : WDVV.AcceptsExchange pW)
    (hGsource : ∀ i, (GetzlerGraphs.expression i).Compatible Z F N)
    (GG : GetzlerRelationGeometry C)
    (hcycle : ∀ x, (Z 1 (Fin 4)).map (GetzlerGraphs.cycle x) = GG.cycle x)
    (pG : RelationCertificate.Presentation 1 (Fin 4) 1 33)
    (hpG : GetzlerGraphs.AcceptsExchange pG)
    (K : PsiForgetFormula P) (hK : PsiBoundaryExpansion.TailCompatible K F N)
    (pPsi : RelationCertificate.Presentation 1 (Fin 1) 2 3)
    (hpPsi : GenusOnePsi.AcceptsExchange pPsi)
    (hpsi : (Z 1 (Fin 1)).LegPsiCompatible P GenusOnePsi.stableArity)
    (hfund : (Z 1 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Fin 1) GenusOnePsi.stableArity)) = 1)
    (hrows : ∀ i, (Z 1 (Fin 1)).map
      (RelationCertificate.interpret GenusOnePsi.columns (GenusOnePsi.rows i)) = 0)
    (hloop : GenusOnePsi.loopExpression.Compatible Z F N)
    (hzeroTerms : ∀ n t, t ∈ PsiBoundaryExpansion.genusZeroTerms 0 n → t.2.Compatible Z F N)
    (honeTerms : ∀ n t, t ∈ PsiBoundaryExpansion.genusOneTerms n → t.2.Compatible Z F N)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hEzero : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (hH : (SurfaceSeed.genusOneHyperplane : SurfaceSeed X).query.eval U = -1 / 8)
    (hE : ∀ i, (SurfaceSeed.genusOneExceptional i : SurfaceSeed X).query.eval U = -1 / 24)
    (hWoutput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Z F N)
    (hGoutput : ∀ n i z, z ∈ (GetzlerGraphs.expression i).addMarkings n → z.Compatible Z F N)
    (pTwo : Exchange) (hpTwo : AcceptsExchange pTwo)
    (hTwoPsi : (Z 2 (Fin 1)).LegPsiCompatible P stableArity)
    (hTwoFund : (Z 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) stableArity)) = 1)
    (hTwoRows : ∀ i : Fin 6, (Z 2 (Fin 1)).map (interpret columns (rows i.castSucc)) = 0)
    (hEL : (Z 1 (Fin 1)).RelabelCompatible (Z 1 (Option (Fin 0)))
      GenusOnePsi.stableArity ellipticSourceStable (finSuccEquiv 0))
    (hLB : (Z 1 (Option (Fin 0))).SeparatingCompatible (Z 1 (Option (Fin 1)))
      (Z 2 (Fin 0 ⊕ Fin 1)) F ellipticSourceStable ellipticMarkedStable)
    (hUA : (Z 2 (Fin 0 ⊕ Fin 1)).RelabelCompatible (Z 2 (Fin 1))
      separatingStable stableArity (Equiv.emptySum (Fin 0) (Fin 1)))
    (hglue : ∀ i, (boundaryTerm i).1.Compatible Z F N)
    (hcotangent : ∀ i, (boundaryTerm i).1.CotangentCompatible Z P)
    (support : X = .hirzebruchOne → ExceptionalPointSupport G)
    (initial : PointEquation X (SurfacePolynomialReduction.variableEval U P))
    (hHtwo : (SurfaceSeed.genusTwoHyperplane : SurfaceSeed X).query.eval U = -1 / 960)
    (hEtwo : ∀ i, (SurfaceSeed.genusTwoExceptional i : SurfaceSeed X).query.eval U = -1 / 2880)
    (a b : SurfaceBasisLabel X) (p q : ℕ) :
    (query a b p q).checkedEval U = some (value X a b p q) := by
  have hs : StableArity 2 (Fin 2) := by simp only [StableArity, Fintype.card_fin]; decide
  rw [SurfaceQuery.checkedEval_of_geometricDomain U _ (Or.inr hs)]
  exact congrArg some (eval_from_initial_values U T laws H hpair P G support initial hHtwo hEtwo
    (degreeZeroOnePointQueryValue?_sound U P RT T laws H hpair Z F N J hWsource hboundary
      pW hpW hGsource GG hcycle pG hpG K hK pPsi hpPsi hpsi hfund hrows hloop hzeroTerms
      honeTerms hline hEzero hH hE hWoutput hGoutput pTwo hpTwo hTwoPsi hTwoFund hTwoRows
      hEL hLB hUA hglue hcotangent) a b p q)

end AxiomaticGW.SurfaceGenusTwo.ClassicalPair

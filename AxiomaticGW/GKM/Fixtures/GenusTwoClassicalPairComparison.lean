/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairBasis
public import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport
public import AxiomaticGW.Surfaces.GenusTwoClassicalPairs

/-! # Comparison of the two ordinary genus-two constant-map reconstructions

The toric Chern pairing and the ordinary marked equations give the same rational
number for every ordered pair of basis states and cotangent powers.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalPairComparison
open BlowupQuantumIdempotents (Index)
open SmallQuantumGeneratorComparison (state)
open ExceptionalMarkedGraphSupport (stateIndex)
open EquivariantCoefficients

theorem state_index (X : SurfaceTarget) (a : SurfaceBasisLabel X) : state X (stateIndex a) = a := by
  revert a
  cases X <;> decide +kernel

/-- The native toric frame specializes to the independent ordinary marked-equation value. -/
theorem ordinary_eq (X : SurfaceTarget) (a b : Index X) (p q : ℕ) :
    GenusTwoClassicalPairBasis.ordinary X a b p q =
      SurfaceGenusTwo.ClassicalPair.value X (state X a) (state X b) p q := by
  by_cases hd : p + q ≤ 3
  · have h (Y : SurfaceTarget) : ∀ (i j : Index Y) (r s : Fin 4),
        GenusTwoClassicalPairBasis.ordinary Y i j r.val s.val =
          SurfaceGenusTwo.ClassicalPair.value Y (state Y i) (state Y j) r.val s.val := by
      cases Y <;> decide +kernel
    exact h X a b ⟨p, by omega⟩ ⟨q, by omega⟩
  · have hsector : GenusTwoClassicalPairBasis.ordinarySector X a b (p + q) = 0 := by
      obtain ⟨n, hn⟩ : ∃ n, p + q = n + 4 := ⟨p+q-4, by omega⟩
      rw [hn]
      rfl
    rw [GenusTwoClassicalPairBasis.ordinary, hsector, mul_zero, SurfaceGenusTwo.ClassicalPair.value,
      if_neg (by omega)]

/-- The same identity accepts ordinary surface labels directly, in their original order. -/
theorem ordinary_eq_labels (X : SurfaceTarget) (a b : SurfaceBasisLabel X) (p q : ℕ) :
    GenusTwoClassicalPairBasis.ordinary X (stateIndex a) (stateIndex b) p q =
      SurfaceGenusTwo.ClassicalPair.value X a b p q := by
  rw [ordinary_eq, state_index, state_index]

/-- Regular specialization of the full two-character function for any two labelled states. -/
theorem specializes_labels (X : SurfaceTarget) (a b : SurfaceBasisLabel X) (p q : ℕ) :
    Specializes (GenusTwoClassicalPairBasis.value X (stateIndex a) (stateIndex b) p q)
      (SurfaceGenusTwo.ClassicalPair.value X a b p q) := by
  rw [← ordinary_eq_labels]
  exact GenusTwoClassicalPairBasis.specializes X _ _ p q

/-- Executable ordinary certificate for two marked points, preserving the complete request. -/
def value? {X : SurfaceTarget} (r : SurfaceQuery X) : Option ℚ :=
  match r.insertions with
  | [a,b] => if r.genus = 2 ∧ r.beta = 0 then
      some (SurfaceGenusTwo.ClassicalPair.value X a.label b.label a.psi b.psi) else none
  | _ => none

/-- Acceptance binds genus, full curve, both basis labels and their ordered powers. -/
theorem value?_eq_some_iff {X : SurfaceTarget} (r : SurfaceQuery X) (n : ℚ) :
    value? r = some n ↔ ∃ (a b : SurfaceBasisLabel X) (p q : ℕ),
      r = SurfaceGenusTwo.ClassicalPair.query a b p q ∧
      n = SurfaceGenusTwo.ClassicalPair.value X a b p q := by
  constructor
  · rcases r with ⟨g, β, marks⟩
    match marks with
    | [⟨a,p⟩, ⟨b,q⟩] =>
      simp only [value?]
      split_ifs with h
      · obtain ⟨rfl,rfl⟩ := h
        intro he
        exact ⟨a,b,p,q,rfl,(Option.some.inj he).symm⟩
      · simp only [false_implies]
    | [] | [_] | _::_::_::_ => simp only [value?, reduceCtorEq, false_implies]
  · rintro ⟨a,b,p,q,rfl,rfl⟩
    simp only [value?, SurfaceGenusTwo.ClassicalPair.query, true_and, if_true]

/-- Nonzero rows with the two marking orders distinguished. Virtual dimension bounds
each surviving exponent by three. -/
def nonzeroRows (X : SurfaceTarget) :
    Finset ((SurfaceBasisLabel X × SurfaceBasisLabel X) × Fin 4 × Fin 4) :=
  Finset.univ.filter fun ((a,b),p,q) ↦ SurfaceGenusTwo.ClassicalPair.value X a b p.val q.val ≠ 0

theorem powers_lt_four {X : SurfaceTarget} {a b : SurfaceBasisLabel X} {p q : ℕ}
    (h : SurfaceGenusTwo.ClassicalPair.value X a b p q ≠ 0) : p < 4 ∧ q < 4 := by
  unfold SurfaceGenusTwo.ClassicalPair.value at h
  split at h
  · omega
  · exact (h rfl).elim

/-- The three ordered support sizes are ten, sixteen and twenty-two, respectively. -/
theorem nonzeroRows_card (X : SurfaceTarget) :
    (nonzeroRows X).card = 10 + 6 * X.blowups := by cases X <;> decide +kernel

theorem nonzeroRows_total :
    (nonzeroRows .plane).card + (nonzeroRows .hirzebruchOne).card + (nonzeroRows .blowupTwo).card =
      48 := by simp only [nonzeroRows_card]; decide

open GenusTwoPsiSquare RelationCertificate
open GenusTwoLocalizationClass (HodgeClasses MarkedBaseChange)
attribute [local instance] strataRealizationModule

/-- The actual equivariant stable-map descendant specializes to the checked ordinary
surface query under the geometric hypotheses of the two independent reconstructions. -/
theorem descendant_specializes {X : SurfaceTarget} {C : StableCurveCohomology ℚ}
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
    (initial : SurfaceGenusTwo.ClassicalPair.PointEquation X
      (SurfacePolynomialReduction.variableEval U P))
    (hHtwo : (SurfaceSeed.genusTwoHyperplane : SurfaceSeed X).query.eval U = -1 / 960)
    (hEtwo : ∀ i, (SurfaceSeed.genusTwoExceptional i : SurfaceSeed X).query.eval U = -1 / 2880)
    {CH : StableCurveCohomology ℚ} {PH : PsiClasses CH} {IH : StableCurveIntegration CH}
    {D : HodgeClasses CH} {CE : StableCurveCohomology Coefficient} {PE : PsiClasses CE}
    {IE : StableCurveIntegration CE}
    (ΩE : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective CE)
    (B : MarkedBaseChange PH IH PE IE 2) (R : GenusTwoClassicalPairGeometry.CurveGeometry PH IH D)
    (hclass : GenusTwoClassicalPairGeometry.RealizesClass X B ΩE D)
    {ME : StableMapDescendants ΩE} {UE : UnstableDescendantConventions ME IE}
    {GE : StableMapIntersection UE} {TE : StableMapStabilization GE}
    (KE : RationalTailIntersection GE TE PE) (a b : SurfaceBasisLabel X) (p q : ℕ) :
    (SurfaceGenusTwo.ClassicalPair.query a b p q).checkedEval U =
        some (SurfaceGenusTwo.ClassicalPair.value X a b p q) ∧
      Specializes (ME.invariant IE 2 (Fin 2) (GenusTwoLocalizationClass.stable 2) 0 ![p,q]
        ![Pi.single (stateIndex a) 1, Pi.single (stateIndex b) 1])
        ((SurfaceGenusTwo.ClassicalPair.query a b p q).eval U) := by
  have ho := SurfaceGenusTwo.ClassicalPair.checkedEval_from_geometry U P RT T laws H hpair Z F N J
    hWsource hboundary pW hpW hGsource GG hcycle pG hpG K hK pPsi hpPsi hpsi hfund hrows hloop
    hzeroTerms honeTerms hline hEzero hH hE hWoutput hGoutput pTwo hpTwo hTwoPsi hTwoFund hTwoRows
    hEL hLB hUA hglue hcotangent support initial hHtwo hEtwo a b p q
  refine ⟨ho, ?_⟩
  have hs : StableArity 2 (Fin 2) := by simp only [StableArity, Fintype.card_fin]; decide
  rw [SurfaceQuery.checkedEval_of_geometricDomain U _ (Or.inr hs), Option.some.injEq] at ho
  rw [ho, ← ordinary_eq_labels]
  exact GenusTwoClassicalPairBasis.descendant_specializes X ΩE B R hclass KE _ _ p q

end AxiomaticGW.GKM.GenusTwoClassicalPairComparison

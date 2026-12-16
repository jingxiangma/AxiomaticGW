/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairStabilization
public import AxiomaticGW.Surfaces.GenusOneDescendants
import AxiomaticGW.Tautological.Fixtures.GenusOnePsiReplay

/-! # Ordinary GW interpretation of a two-marked elliptic certificate

The certificate gives a regular limit and a checked evaluation for the
same labelled ordinary query. The ordinary genus-one reconstruction theorem
identifies this value with the stable-map descendant under its original
geometric and seed hypotheses. Two elliptic markings are stable even at
curve class zero.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticPairGW

open EquivariantCoefficients
open EllipticPairStabilization (stable)

variable {X : SurfaceTarget} {C : StableCurveCohomology ℚ}
    {Omega : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Omega} {I : StableCurveIntegration C}
    (U : UnstableDescendantConventions M I) (P : PsiClasses C)

variable (T : SurfaceTheoryIdentification X Omega) (laws : DescendantStringDilatonLaws M I)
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
  {G : StableMapIntersection U} {St : StableMapStabilization G}
  (Tail : RationalTailIntersection G St P)

include T laws H hpair Z F N J hWsource hboundary pW hpW hGsource GG hcycle pG hpG
  K hK hpsi hfund hrows hloop hzeroTerms honeTerms hline hEzero hH hE
  hWoutput hGoutput Tail

/-- Preserve both original insertion labels and powers when interpreting
the specialization and query proofs of a two-marked native certificate. -/
theorem specializes_invariant {β : X.Curve} {i j : SurfaceBasisLabel X} {a b : ℕ}
    {f : Coefficient} {c : ℚ} (hf : Specializes f c)
    (hc : SurfaceGenusOne.queryValue? ⟨1, β, [⟨i, a⟩, ⟨j, b⟩]⟩ = some c) :
    Specializes f (M.invariant I 1 (Fin 2) stable β ![a, b] ![i.value, j.value]) := by
  let q : SurfaceQuery X := ⟨1, β, [⟨i, a⟩, ⟨j, b⟩]⟩
  change SurfaceGenusOne.queryValue? q = some c at hc
  rw [SurfaceGenusOne.queryValue?_eq_checkedEval U P T laws H hpair Z F N J hWsource hboundary
    pW hpW hGsource GG hcycle pG hpG K hK GenusOnePsiReplay.presentation
    GenusOnePsiReplay.accepted hpsi hfund hrows hloop hzeroTerms honeTerms
    hline hEzero hH hE hWoutput hGoutput Tail q rfl,
    SurfaceQuery.checkedEval_of_geometricDomain U q (Or.inr stable)] at hc
  have hv : q.eval U = c := Option.some.inj hc
  have eq : M.invariant I 1 (Fin 2) stable β ![a, b] ![i.value, j.value] = q.eval U := by
    rw [← U.invariant_of_stable 1 (Fin 2) stable, SurfaceQuery.eval]
    change U.invariant 1 (Fin 2) β ![a, b] ![i.value, j.value] = U.invariant 1 (Fin 2) β _ _
    congr 1 <;> funext s <;> fin_cases s <;> rfl
  rwa [eq, hv]

end AxiomaticGW.GKM.EllipticPairGW

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticCoverComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization

/-! # Ordinary GW interpretation of the primitive elliptic packet

The first descendant uses the finite calibration archive. All higher powers
use the anticanonical commutator and the two surviving elliptic ancestors.
The ordinary comparison uses the same full curve and labelled insertion as
the sum over the original fixed loci, including the ruling of the first blowup.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients PrimitiveEllipticReplay
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator state)
open GenusOnePsi (stableArity)

private theorem bind_row {X : SurfaceTarget} {b : X.Curve} {j : Index X}
    {q : SurfaceQuery X} {f e : Coefficient} {v : ℚ}
    (hf : f = e) (hr : Specializes e v)
    (hq : q = ⟨1, b, [⟨state X j, 1⟩]⟩) (hval : SurfaceGenusOne.queryValue? q = some v) :
    ∃ c, Specializes f c ∧ SurfaceGenusOne.queryValue? ⟨1, b, [⟨state X j, 1⟩]⟩ = some c :=
  ⟨v, hf ▸ hr, hq ▸ hval⟩

/-- A single archive row binds the complete equivariant expression, ordinary
value, full class and marked state to the same genus-one query. -/
private theorem generator_one_query (X : SurfaceTarget) (d : Direction X) (j : Index X) :
    ∃ c, Specializes (PrimitiveElliptic.descendant X d j) c ∧
      SurfaceGenusOne.queryValue? ⟨1, generator X d, [⟨state X j, 1⟩]⟩ = some c := by
  cases X <;> fin_cases d
  · exact bind_row (Plane.Generator0.descendant_accepted j)
      (Plane.Generator0.specializes 1 j)
      (Plane.Generator0.frame 1 j) (Plane.Generator0.ordinary_replay 1 j)
  · exact bind_row (OneBlowup.Generator0.descendant_accepted j)
      (OneBlowup.Generator0.specializes 1 j)
      (OneBlowup.Generator0.frame 1 j) (OneBlowup.Generator0.ordinary_replay 1 j)
  · exact bind_row (OneBlowup.Generator1.descendant_accepted j)
      (OneBlowup.Generator1.specializes 1 j)
      (OneBlowup.Generator1.frame 1 j) (OneBlowup.Generator1.ordinary_replay 1 j)
  · exact bind_row (TwoBlowups.Generator0.descendant_accepted j)
      (TwoBlowups.Generator0.specializes 1 j)
      (TwoBlowups.Generator0.frame 1 j) (TwoBlowups.Generator0.ordinary_replay 1 j)
  · exact bind_row (TwoBlowups.Generator1.descendant_accepted j)
      (TwoBlowups.Generator1.specializes 1 j)
      (TwoBlowups.Generator1.frame 1 j) (TwoBlowups.Generator1.ordinary_replay 1 j)
  · exact bind_row (TwoBlowups.Generator2.descendant_accepted j)
      (TwoBlowups.Generator2.specializes 1 j)
      (TwoBlowups.Generator2.frame 1 j) (TwoBlowups.Generator2.ordinary_replay 1 j)

/-- The first descendant in the bounded packet uses its retained generator direction. -/
theorem elliptic_descendant_one_query (X : SurfaceTarget) (d : Fin (count X)) (j : Index X) :
    ∃ c, Specializes (PrimitiveElliptic.descendant X (direction X d) j) c ∧
      SurfaceGenusOne.queryValue? ⟨1, curve X d, [⟨state X j, 1⟩]⟩ = some c :=
  generator_one_query X (direction X d) j

/-- The complete equivariant one-marked descendant in any primitive direction. -/
def ellipticValue (X : SurfaceTarget) (d : Direction X) (j : Index X) : ℕ → Coefficient
  | 0 => 0
  | 1 => PrimitiveElliptic.descendant X d j
  | m + 2 => PrimitiveEllipticAllPowers.value X d m j

/-- The full class specializes after integration. No individual fixed-locus
summand or separate Hodge term is required to have an ordinary limit. -/
theorem ellipticValue_query (X : SurfaceTarget) (d : Direction X) (j : Index X) (n : ℕ) :
    ∃ c, Specializes (ellipticValue X d j n) c ∧
      SurfaceGenusOne.queryValue? ⟨1, generator X d, [⟨state X j, n⟩]⟩ = some c := by
  match n with
  | 0 =>
    refine ⟨0, ?_, ?_⟩
    · simpa only [map_zero, ellipticValue] using specializes_of_eq_polynomial 0 rfl
    · revert d j
      cases X <;> decide +kernel
  | 1 => exact generator_one_query X d j
  | m + 2 => exact PrimitiveEllipticAllPowers.specializes_query X d m j

/-- Integrate the toric fan sum with the normalized cotangent volume. -/
theorem elliptic_cover_integral (X : SurfaceTarget) (d : Direction X) (j : Index X) (n : ℕ)
    {CE : StableCurveCohomology Coefficient} {IE : StableCurveIntegration CE}
    (FE : ForgetfulPushforward CE IE) (PE : PsiClasses CE)
    (laws : EllipticCoverStabilization.Laws FE PE)
    (vol : IE.integrate 1 (Fin 1) stableArity (PE.psi 1 (Fin 1) stableArity 0) = 1 / 24) :
    IE.integrate 1 (Fin 1) stableArity (EllipticCoverFan.classValue X d j FE PE n) =
      ellipticValue X d j n := by
  match n with
  | 0 =>
    rw [EllipticCoverFan.classValue_zero X d j FE PE laws, map_smul,
      IE.integrate_of_degree_ne 1 _ stableArity 0 1 SetLike.GradedOne.one_mem (by decide),
      smul_zero, ellipticValue]
  | 1 =>
    rw [EllipticCoverFan.classValue_one X d j FE PE laws,
      EllipticCoverStabilization.integrate_normal PE vol, ellipticValue]
    ring
  | m + 2 =>
    rw [EllipticCoverFan.classValue_high X d j FE PE laws,
      EllipticCoverStabilization.integrate_normal PE vol, ellipticValue]
    ring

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

/-- Interpret a specialized one-marked genus-one query at the same positive
curve, basis insertion and cotangent power in the ordinary stable-map theory. -/
theorem one_marked_gw (β : X.Curve) (hβ : β ≠ 0) (j : Index X) (n : ℕ)
    {f : Coefficient} {c : ℚ} (hf : Specializes f c)
    (hc : SurfaceGenusOne.queryValue? ⟨1, β, [⟨state X j, n⟩]⟩ = some c) :
    Specializes f (M.invariant I 1 (Fin 1) stableArity β (fun _ ↦ n)
      (fun _ ↦ (state X j).value)) := by
  let q : SurfaceQuery X := ⟨1, β, [⟨state X j, n⟩]⟩
  change SurfaceGenusOne.queryValue? q = some c at hc
  rw [SurfaceGenusOne.queryValue?_eq_checkedEval U P T laws H hpair Z F N J hWsource hboundary
    pW hpW hGsource GG hcycle pG hpG K hK GenusOnePsiReplay.presentation
    GenusOnePsiReplay.accepted hpsi hfund hrows hloop hzeroTerms honeTerms
    hline hEzero hH hE hWoutput hGoutput Tail q rfl,
    SurfaceQuery.checkedEval_of_geometricDomain U q (Or.inl hβ)] at hc
  have hv : q.eval U = c := Option.some.inj hc
  have eq : M.invariant I 1 (Fin 1) stableArity β (fun _ ↦ n)
      (fun _ ↦ (state X j).value) = q.eval U := by
    rw [← U.invariant_of_stable 1 (Fin 1) stableArity, SurfaceQuery.eval]
    change U.invariant 1 (Fin 1) β (fun _ ↦ n) (fun _ ↦ (state X j).value) =
      U.invariant 1 (Fin 1) β _ _
    congr 1 <;> funext s <;> fin_cases s <;> rfl
  rwa [eq, hv]

/-- The exact primitive expression agrees after specialization with the ordinary
stable-map invariant, with the original surface theory and reconstruction inputs. -/
theorem ellipticValue_gw (d : Direction X) (j : Index X) (n : ℕ) :
    Specializes (ellipticValue X d j n)
      (M.invariant I 1 (Fin 1) stableArity (generator X d) (fun _ ↦ n)
        (fun _ ↦ (state X j).value)) := by
  obtain ⟨c, hf, hc⟩ := ellipticValue_query X d j n
  exact one_marked_gw U P T laws H hpair Z F N J hWsource hboundary pW hpW hGsource GG
    hcycle pG hpG K hK hpsi hfund hrows hloop hzeroTerms honeTerms hline hEzero hH hE hWoutput
    hGoutput Tail (generator X d) (PrimitiveEllipticAllPowers.generator_ne_zero X d) j n hf hc

/-- The integral of the complete elliptic localization class in the toric fan
has the ordinary GW specialization for every one-marked primitive query. -/
theorem elliptic_cover_gw
    {CE : StableCurveCohomology Coefficient} {IE : StableCurveIntegration CE}
    (FE : ForgetfulPushforward CE IE) (PE : PsiClasses CE)
    (ops : EllipticCoverStabilization.Laws FE PE)
    (vol : IE.integrate 1 (Fin 1) stableArity (PE.psi 1 (Fin 1) stableArity 0) = 1 / 24)
    (d : Direction X) (j : Index X) (n : ℕ) :
    Specializes
      (IE.integrate 1 (Fin 1) stableArity (EllipticCoverFan.classValue X d j FE PE n))
      (M.invariant I 1 (Fin 1) stableArity (generator X d) (fun _ ↦ n)
        (fun _ ↦ (state X j).value)) := by
  rw [elliptic_cover_integral X d j n FE PE ops vol]
  exact ellipticValue_gw U P T laws H hpair Z F N J hWsource hboundary pW hpW hGsource GG
    hcycle pG hpG K hK hpsi hfund hrows hloop hzeroTerms honeTerms hline hEzero hH hE hWoutput
    hGoutput Tail d j n

/-- The complete native packet specializes to the ordinary stable-map
descendant, using the original genus-zero and genus-one reconstruction inputs. -/
theorem elliptic_descendant_one_gw
    {CE : StableCurveCohomology Coefficient} {IE : StableCurveIntegration CE}
    (ZE : StrataRealization CE 1 (Fin 1)) (PE : PsiClasses CE)
    (FE : ForgetfulPushforward CE IE) (NE : NonseparatingPushforward CE IE)
    (he : EllipticRealization ZE PE FE NE) (d : Fin (count X)) (j : Index X)
    (hb : curve X d ∈ X.effective.bounded (bound X)) :
    Specializes (PacketDescendant.descendant (frame X) (certified X) stableArity ZE PE IE
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) hb 1 (fun _ ↦ Pi.single j 1))
      (M.invariant I 1 (Fin 1) stableArity (curve X d) 1 (fun _ ↦ (state X j).value)) := by
  rw [elliptic_descendant_one X d j hb ZE PE FE NE he]
  exact ellipticValue_gw U P T laws H hpair Z F N J hWsource hboundary pW hpW hGsource GG
    hcycle pG hpG K hK hpsi hfund hrows hloop hzeroTerms honeTerms hline hEzero hH hE hWoutput
    hGoutput Tail (direction X d) j 1

end AxiomaticGW.GKM.PrimitiveNovikovWindow

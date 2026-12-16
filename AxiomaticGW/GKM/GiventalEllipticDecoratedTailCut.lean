/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketEllipticFirstOrder
public import AxiomaticGW.GKM.GiventalDecoratedRationalTail
public import AxiomaticGW.GKM.GiventalHandleDecoratedTailMultiplicity

/-! # Opening an elliptic handle across a cotangent-decorated tail

All original powers on the bridge survive on the ordered rational normalization.
The two flags of the new loop receive zero powers. The attaching flags of the
old bridge may carry independent powers on its main and tail vertices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailCut

open GiventalRefinementEnumeration GiventalBoundaryLifts GiventalBoundaryType GiventalNodeOrbits
open GiventalBoundaryContraction GiventalNodeFactorization GiventalHandleTransverse
open GiventalRefinementOrbits GiventalRefinementTerms GiventalRefinementDecoration
open GiventalHandleCutInjective GiventalRationalTailRestriction GiventalDecoratedRationalTail

variable {S M V : Type} [Fintype S] [Fintype M] [Fintype V]
    (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (p : Option M → ℕ) (q : Option V → ℕ)

private abbrev src := bare (sourceGraph h k e).graph
private abbrev dst := ((bridge h k).relabel e).decoratedGraph (p,q)
private abbrev norm := (cutTail h k e).decoratedGraph (cutMainPowers p,q)

/-- The old edge and both its incident powers use the original branch numbering. -/
private def decoratedLift : Maps (src h k e) (dst h k e p q) :=
  twoEdgeMap rfl rfl (newFlag (cutTail h k e).graph) (Equiv.refl _)

private theorem decoratedLift_contracts : ContractsTo (decoratedLift h k e p q) := by
  obtain ⟨f, hf, hg⟩ := tailLift_contracts h k e
  let F : VertexMap (decoratedLift h k e p q) := ⟨f.toFun, f.incident, f.same, f.onto⟩
  exact ⟨F, hf, hg⟩

private theorem oldLeg (s : S) :
    (norm h k e p q).nonseparating.legPsiPower s = (dst h k e p q).legPsiPower s := by
  obtain ⟨z,rfl⟩ := e.surjective s
  cases z with
  | inl x =>
    have eq : (cutLabels e).symm (some (some (e (.inl x)))) = .inl (some (some x)) :=
      (cutLabels e).symm_apply_eq.mpr rfl
    change ((bridge (StableArity.double_option_iff.mpr h) k).decoratedGraph
      (cutMainPowers p,q)).legPsiPower _ = ((bridge h k).decoratedGraph (p,q)).legPsiPower _
    rw [eq, Equiv.symm_apply_apply]
    rfl
  | inr x =>
    have eq : (cutLabels e).symm (some (some (e (.inr x)))) = .inr x :=
      (cutLabels e).symm_apply_eq.mpr rfl
    change ((bridge (StableArity.double_option_iff.mpr h) k).decoratedGraph
      (cutMainPowers p,q)).legPsiPower _ = ((bridge h k).decoratedGraph (p,q)).legPsiPower _
    rw [eq, Equiv.symm_apply_apply]
    rfl

private theorem align (u : Symbol (src h k e) →₀ ℕ)
    (hl : ∀ j, u (.leg j) = (dst h k e p q).legPsiPower j)
    (hκ : ∀ v a, u (.kappa v a) = 0)
    (ht : ∀ b, u (.flag ((0 : Fin 2), b)) = (dst h k e p q).halfEdgePsiPower (0 : Fin 1) b)
    (hb : ∀ b, u (.flag ((1 : Fin 2), b)) = 0) :
    term (src h k e) (decoratedLift h k e p q).boundary u =
      reglueClass ((cutTail h k e).decoratedStratum (cutMainPowers p,q)) := by
  apply Quotient.sound
  refine ⟨{ graphIso := StableGraphCode.Iso.refl _
            kappaPower_comm := ?_
            legPsiPower_comm := ?_
            halfEdgePsiPower_comm := ?_ }, rfl⟩
  · intro v a
    change (norm h k e p q).nonseparating.kappaPower v a = u (.kappa v a)
    rw [hκ]
    fin_cases v <;> rfl
  · exact fun j ↦ (oldLeg h k e p q j).trans (hl j).symm
  · intro j b
    change (norm h k e p q).nonseparating.halfEdgePsiPower j b = u (.flag (j,b))
    change Fin 2 at j
    fin_cases j
    · refine Eq.trans ?_ (ht b).symm
      fin_cases b <;> rfl
    · refine Eq.trans ?_ (hb b).symm
      fin_cases b <;> rfl

open GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalHandleDecoratedTailMultiplicity

/-- The complete raw orbit sum is a single reglued, decorated normalization with
coefficient one, including asymmetric powers at the two old bridge flags. -/
theorem decorated_tail_rawBasis (s : StableArity 1 S) :
    rawBasis (((bridge h k).relabel e).decoratedStratum (p,q)) (OrderedBoundary.handle s) =
      Finsupp.single (reglueClass ((cutTail h k e).decoratedStratum (cutMainPowers p,q))) 1 := by
  let m := decoratedLift h k e p q
  have hc := decoratedLift_contracts h k e p q
  obtain ⟨f,_,_⟩ := (show ContractsTo m from hc)
  obtain ⟨b⟩ := tailLift_boundary h k e s
  let genus := (((bridge h k).relabel e).decoratedGraph_totalGenus (p,q))
  have lift := rawBasis_of_lift m f hc b rfl rfl genus rfl genus
  refine lift.trans (congrArg (fun t ↦ Finsupp.single t 1) ?_)
  apply align
  · exact exponents_leg m f _
  · intro v i
    rw [exponents_kappa m f]
    generalize f.toFun v = w
    fin_cases w <;> rfl
  · intro i
    exact exponents_flag m f _ ((0 : Fin 1), i)
  · exact exponents_boundary m f _ (transverse_of_two m rfl rfl)

/-- Cutting the ordered handle produces the decorated bridge on the rational
normalization, preserving its two independent attaching-point powers. -/
theorem cut_decorated_tail (s : StableArity 1 S) :
    cut 0 (rawBasis (((bridge h k).relabel e).decoratedStratum (p,q))
      (OrderedBoundary.handle s)) =
        StrataModule.basis ((cutTail h k e).decoratedStratum (cutMainPowers p,q)) := by
  rw [decorated_tail_rawBasis h k e p q s, cut_single, cut_reglue, Option.elim_some, one_smul]

open PsiBoundaryExpansion
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- The actual pullback agrees with the formal marked-orbit calculation for
all cotangent powers on the two vertices and the two flags of the old bridge. -/
theorem decorated_tail_comparison (s : StableArity 1 S) (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (Z : ∀ l W, [Fintype W] → StrataRealization C l W)
    (ht : ((bridge h k).relabel e).Compatible Z F N)
    (pt : ((bridge h k).relabel e).CotangentCompatible Z P)
    (hs : (cutTail h k e).Compatible Z F N) (ps : (cutTail h k e).CotangentCompatible Z P) :
    let x := ((bridge h k).relabel e).decoratedStratum (p,q)
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) =
      realize (Z 0 (Option (Option S))) (extend K (rawBasis x (OrderedBoundary.handle s))) := by
  dsimp only
  rw [realize_extend, cut_decorated_tail h k e p q s]
  exact bridge_stratum F B P Kψ hK H Z h k e p q ht pt hs ps

end AxiomaticGW.GKM.GiventalEllipticTailCut

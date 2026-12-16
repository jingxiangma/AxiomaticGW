/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleEvaluation
public import AxiomaticGW.GKM.GiventalHandleRationalDivisors

/-! # Realizing the graph sum on the rational elliptic normalization

Opening the handle yields two ordered markings. The rational graph sum retains
kappa, all old and new cotangents, and the two classes of separating divisors
distinguished by the placement of the ordered markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleLower
open TautologicalStratum GiventalGraphAction GiventalEllipticSelfPullback
open GiventalEllipticDivisorShapes GiventalEllipticTailCut GiventalRationalTailRestriction
open GiventalEllipticHandleEvaluation GiventalDivisorStrata GiventalHandleRationalDivisors
variable {S : Type} [Fintype S]
variable {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
  {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
  (N : NonseparatingPushforward C I) (P : PsiClasses C)
  (Z : ∀ l V, [Fintype V] → StrataRealization C l V)

/-- The proper gluing map realizes each separating divisor on the normalization
with its original labels and raw pushforward multiplicity. -/
theorem split_value (q : Split (Option (Option S))) (hq : q.expression.Compatible Z F N) :
    (Z 0 _).map (StrataModule.basis q.expression.stratum) = q.value F :=
  q.expression.map_stratum_eq_classValue Z F N hq

/-- Opening an elliptic tail leaves both new marks on the former elliptic component,
giving the same geometric divisor as its label-preserving base change. -/
theorem tail_value {M V : Type} [Fintype M] [Fintype V] (s : StableArity 1 S)
    (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (hz : (cutTail h k e).Compatible Z F N) :
    (Z 0 _).map (StrataModule.basis (cutTail h k e).stratum) =
      (EllipticDivisor.tail h k e).onHandle U F P s :=
  (cutTail h k e).map_stratum_eq_classValue Z F N hz

variable [DecidableEq S]

/-- Local realization laws on the rational normalization and on the curve with
one further marking used to evaluate the kappa generator. -/
structure Geometry (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S) where
  one : (Z 0 (Option (Option S))).map (StrataModule.basis
    (fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1
  leg : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s)
  kappa : (Z 0 (Option (Option S))).KappaForgetfulCompatible (Z 0 _) U
    (StableArity.double_option_iff.mpr s) 1
  newLeg : (Z 0 (Option (Option (Option S)))).LegPsiCompatible P
    (StableArity.double_option_iff.mpr s).option
  newOne : (Z 0 (Option (Option (Option S)))).map (StrataModule.basis
    (fundamental 0 _ (StableArity.double_option_iff.mpr s).option)) = 1
  together : ∀ t : Tail S, (sameSplit t).expression.Compatible Z F N
  opposite : ∀ k : Index n, (labelled n e k).expression.Compatible Z F N

variable (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S)
    (geom : Geometry U F N P Z s n e)

include geom in
/-- The same-side canonical presentation realizes the original elliptic tail
on the handle under its given raw separating-gluing law. -/
theorem sameSide_value (t : Tail S) :
    (Z 0 _).map (StrataModule.basis (sameSide t)) =
      (EllipticDivisorIndex.tail t).presentation.onHandle U F P s :=
  split_value F N Z (sameSplit t) (geom.together t)

include geom in
/-- At jet order one the graph sum on the rational normalization has the smooth
term, the kappa class, the old cotangents, the same-side tails, the two branch
cotangents and the opposite-side divisors, each with its actual input coefficient. -/
theorem lower {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    (J : Factors 1 A ι W) (out : A → L) (a : Option (Option S) → W) :
    let sn := StableArity.double_option_iff.mpr s
    let w (x : TautologicalStratum 0 (Option (Option S))) := out (J.stratumCoefficient x a)
    J.graphClass out 0 (Z 0 (Option (Option S))) a =
      w (fundamental 0 _ sn) • (1 : C.H 0 (Option (Option S))) +
      w (kappaGenerator 0 _ sn 1) • P.kappa U 0 _ sn 1 +
      (∑ j : S, w (oneVertex 0 _ sn 0 (Pi.single (some (some j)) 1)) •
        P.psi 0 _ sn (some (some j))) +
      (∑ t : Tail S, w (sameSide t) • (EllipticDivisorIndex.tail t).presentation.onHandle U F P s) +
      (∑ b : Bool, let u : Option (Option S) := if b then none else some none
        w (oneVertex 0 _ sn 0 (Pi.single u 1)) • P.psi 0 _ sn u) +
      ∑ k : Index n, w (labelled n e k).expression.stratum • (labelled n e k).value F := by
  let labelEq : DecidableEq (Option (Option S)) := inferInstance
  classical
  let sn := StableArity.double_option_iff.mpr s
  let f (x : TautologicalStratum 0 (Option (Option S))) :=
    out (J.stratumCoefficient x a) • (Z 0 _).map (StrataModule.basis x)
  have enumeration : @boundedStrata (Option (Option S)) _ (Classical.decEq _) 0 1 =
      @boundedStrata _ _ labelEq 0 1 :=
    congrArg (fun d : DecidableEq (Option (Option S)) ↦ @boundedStrata _ _ d 0 1)
      (Subsingleton.elim _ _)
  unfold Factors.graphClass
  rw [enumeration]
  change (∑ x ∈ @boundedStrata (Option (Option S)) _ labelEq 0 1, f x) = _
  rw [sum_frame s n e f]
  dsimp only [f]
  simp only [geom.one,
    (Z 0 _).map_kappaGenerator (Z 0 _) U P sn 1 geom.kappa geom.newLeg geom.newOne,
    rational_psi P sn (Z 0 _) _ geom.leg geom.one, sameSide_value U F N P Z s n e geom,
    split_value F N Z _ (geom.opposite _)]
  rfl

end AxiomaticGW.GKM.GiventalEllipticHandleLower

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandle
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeNormalization

/-! # Genus-two bare handle restriction from the Picard relation

The one-marked discriminant relation is `20 λ₁ = rawLoop + 4 δ₁`.
On the loop normalization the Hodge class is the elliptic raw loop divided by
24. Hence the raw genus-two loop restricts to five sixths of the elliptic raw
loop minus four copies of the restricted separating divisor. Mixed transverse
base change evaluates this last term against any normalization insertion.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandlePicard

open GiventalGenusTwoHandle LoopSeparatingGysin PsiBoundaryExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- One-marked Picard expression on the genus-one normalization, in raw gluing conventions. -/
def picardValue (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) :
    C.H 1 LoopLabels :=
  (algebraMap ℚ R (5 / 6)) • LoopSquareGysin.doublePush N 1 -
    (algebraMap ℚ R 4) • LoopSquareGysin.outerPull C (separatingPush F 1)

/-- Pulling back the discriminant and the first Hodge restriction determines the bare
handle without any self-intersection comparison. -/
theorem one_mark (L : C.H 2 (Fin 1))
    (hD : (algebraMap ℚ R 20) • L = loopPush N 1 + (algebraMap ℚ R 4) • separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C L =
      (algebraMap ℚ R (1 / 24)) • LoopSquareGysin.doublePush N 1) :
    LoopSquareGysin.outerPull C (loopPush N 1) = picardValue F N := by
  have h := congrArg (LoopSquareGysin.outerPull C).toLinearMap hD
  simp only [map_smul, map_add, AlgHom.toLinearMap_apply] at h
  rw [hL, smul_smul, ← map_mul] at h
  have coeff : (20 : ℚ) * (1 / 24) = 5 / 6 := by norm_num
  rw [coeff] at h
  exact eq_sub_of_add_eq h.symm

/-- The discriminant determines the bare handle for every finite marking set, including empty. -/
theorem raw_irreducible (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (L : C.H 2 (Fin 1))
    (hD : (algebraMap ℚ R 20) • L = loopPush N 1 + (algebraMap ℚ R 4) • separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C L =
      (algebraMap ℚ R (1 / 24)) • LoopSquareGysin.doublePush N 1) (S : Type) [Fintype S] :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) 1) =
      basePull C S (sectionRestriction I (picardValue F N)) :=
  raw_from_one_mark B H vol _ (one_mark L hD hL) S

section Packet
variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {D : GenusTwoLocalizationClass.HodgeClasses C}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The PPZ packet relation gives the class-level discriminant in the concrete raw
operators. Its two coefficients account for the loop's branch involution. -/
theorem packet_discriminant (B : GenusTwoHodgePicardMoments.PicardRealization D F N A) :
    (20 : ℚ) • (D.first 1 : C.H 2 (Fin 1)) =
      loopPush N 1 + (4 : ℚ) • separatingPush F 1 := by
  rw [B.first, HodgeGenusTwoPicard.map_degree_one _ B.row,
    HodgeGenusTwoPicard.map_boundary A F N B.loopMap B.separatingMap,
    HodgeLoopSeparatingProduct.loop_operator_value,
    HodgeLoopSeparatingProduct.separating_operator_value,
    smul_smul, smul_add, smul_smul, smul_smul]
  norm_num

/-- A rational realization of the saved Picard packet and the elliptic restriction
of the first Hodge class discharge both one-marked comparisons. -/
theorem packet_one_mark (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (hL : C.nonseparating 1 (Fin 1) (stable _) (D.first 1) =
      EllipticHodge.ellipticBoundary N loopStable) :
    LoopSquareGysin.outerPull C (loopPush N 1) = picardValue F N :=
  one_mark _ (packet_discriminant B) hL

end Packet

/-- Pair the one-marked Picard expression with an arbitrary test class. The
separating contribution has two transverse terms, distinguished by which
elliptic component carries the second node. No self-Gysin hypothesis occurs. -/
theorem picardValue_pair (G : MixedGysinCompatible N) (z : C.H 1 LoopLabels) :
    I.integrate 1 LoopLabels loopStable (picardValue F N * z) =
      algebraMap ℚ R (5 / 6) * I.integrate 1 LoopLabels loopStable
          (LoopSquareGysin.doublePush N 1 * z) -
        algebraMap ℚ R 4 * I.tensorIntegral 1 1 _ _ markedStable unmarkedStable
          (leftPush N (leftOtherPull C z) + rightPush N (rightOtherPull C z)) := by
  have mixed : I.integrate 1 LoopLabels loopStable (LoopSquareGysin.outerPull C
      (separatingPush F 1) * z) = I.tensorIntegral 1 1 _ _ markedStable unmarkedStable
        (leftPush N (leftOtherPull C z) + rightPush N (rightOtherPull C z)) := by
    change I.integrate 1 _ _ (C.nonseparating 1 (Fin 1) _ (separatingPush F 1) * z) = _
    rw [← N.integrate_mul_push, mul_comm]
    change I.integrate 2 _ _ (loopPush N z * separatingPush F 1) = _
    rw [product_of_mixedGysin F N G, mul_one]
    change I.integrate 2 _ _ (C.rename 2 _ _ _ _ _ (F.push 1 1 _ _ _ _ _)) = _
    rw [I.integrate_rename]
    exact F.integrate_push 1 1 _ _ markedStable unmarkedStable _
  rw [picardValue, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul, mixed,
    smul_eq_mul, smul_eq_mul]

end AxiomaticGW.GKM.GiventalGenusTwoHandlePicard

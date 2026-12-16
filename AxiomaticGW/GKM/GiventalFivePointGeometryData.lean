/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointLabels
public import AxiomaticGW.Tautological.KappaRealization

/-! # Realizations for one separating boundary of the five-pointed rational curve

The three labelled graph families share a realization at each intermediate
marking set. Each gluing compatibility concerns a raw pushforward or a
relabelling. No restriction formula is part of the input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointGeometry

open GiventalFivePointLabels TautologicalStratum PsiBoundaryExpansion
open GiventalNodeFactorization (bridge)
open GiventalRationalTailNested (ambientLabels outerStable middleStable)
open GiventalRationalTailRestriction (rightLabels)
open GiventalRationalTailCrossing (labels)

local notation "three" => StableArity.zero_option_fin_two

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

/-- Elementary geometric operations on the five-point target, its two factors
and the additional labels used in kappa and gluing realizations. -/
structure Geometry (Z : StrataRealization C 0 Marks)
    (V : StrataRealization C 0 (Option (Fin 3))) (U : StrataRealization C 0 (Option (Fin 2))) where
  /-- Integration used to define the proper pushforwards. -/
  integration : StableCurveIntegration C
  /-- Forgetting one auxiliary marking. -/
  forget : ForgetfulPushforward C integration
  /-- Separating gluing with ordered components. -/
  sep : SeparatingPushforward C integration
  /-- Handle gluing in the forgetful compatibility laws. -/
  irr : NonseparatingPushforward C integration
  /-- Marked cotangent classes. -/
  psi : PsiClasses C
  /-- Cotangent pullback across forgetting. -/
  psiForget : PsiForgetFormula psi
  /-- Comparison of two successive forgetful maps. -/
  square : ForgetfulSquareCompatibility forget sep
  /-- Base change for a new label at each type of node. -/
  baseChange : GluingForgetfulCompatibility sep irr
  /-- The cotangent correction is the labelled section. -/
  tail : TailCompatible psiForget sep irr
  /-- Forgetting the extra marking contracts the section. -/
  sectionLaw : TailForgetCompatible C
  /-- Common auxiliary realizations for the labelled gluing expressions. -/
  family : ∀ g S, [Fintype S] → StrataRealization C g S
  /-- The ambient realization in this family is the supplied one. -/
  ambient : family 0 Marks = Z
  /-- The four-point realization in this family is the supplied one. -/
  left : family 0 (Option (Fin 3)) = V
  /-- The three-point realization in this family is the supplied one. -/
  right : family 0 (Option (Fin 2)) = U
  /-- Five-point fundamental stratum. -/
  one : Z.map (StrataModule.basis (fundamental 0 _ total)) = 1
  /-- Four-point fundamental stratum. -/
  main_one : V.map (StrataModule.basis (fundamental 0 _ main)) = 1
  /-- Three-point fundamental stratum. -/
  rational_one : U.map (StrataModule.basis (fundamental 0 _ three)) = 1
  /-- The gluing map defining the chosen separating boundary. -/
  join : V.SeparatingCompatible U Z sep main three
  /-- Five-point cotangent decorations. -/
  leg : Z.LegPsiCompatible psi total
  /-- Four-point cotangent decorations, including the new flag. -/
  main_leg : V.LegPsiCompatible psi main
  /-- Ambient kappa as a forgotten cotangent. -/
  kappa : Z.KappaForgetfulCompatible (family 0 _) forget total 1
  /-- Main component kappa as a forgotten cotangent. -/
  main_kappa : V.KappaForgetfulCompatible (family 0 _) forget main 1
  /-- Cotangents on the universal curve of the target. -/
  new_leg : (family 0 (Option Marks)).LegPsiCompatible psi total.option
  /-- Cotangents on the universal curve of the main factor. -/
  main_new_leg : (family 0 (Option (Option (Fin 3)))).LegPsiCompatible psi main.option
  /-- Fundamental class on the universal curve of the target. -/
  new_one : (family 0 _).map (StrataModule.basis (fundamental 0 _ total.option)) = 1
  /-- Fundamental class on the universal curve of the main factor. -/
  main_new_one : (family 0 _).map (StrataModule.basis (fundamental 0 _ main.option)) = 1
  /-- Divisors enclosing the chosen tail. -/
  nested : ∀ i, ((bridge three (outerStable three (Fin 1))).relabel
    (ambientLabels (choose i) (Fin 2))).Compatible family sep irr
  /-- Residual four-point divisors after removing the chosen tail. -/
  inner : ∀ i, ((bridge three (middleStable (Fin 1))).relabel
    (rightLabels (choose i))).Compatible family sep irr
  /-- Divisors for which the two markings on the chosen tail are separated. -/
  crossed : ∀ i j, ((bridge crossMain crossTail).relabel
    (labels (choose i) (chooseTwo j))).Compatible family sep irr

end AxiomaticGW.GKM.GiventalFivePointGeometry

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketElliptic
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassical

/-! # The one-marked elliptic class at curve zero

The constant component of a native projection recovers the classical frame
and Bernoulli loop even when the selected generator lies outside the first
positive energy window. The flat-unit laws determine the translation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)
open GiventalNovikovClassical (surfaceClass_zero augmentation)
open PrimitiveNovikovWindow (EllipticRealization representative representative_zero)

variable (X : SurfaceTarget) (d : Direction X) {E : ℕ}
    (hb : generator X d ∈ X.effective.bounded E)

include hb in
private theorem zero_representative {v : NovikovSeries X.effective Coefficient}
    {a : FirstOrderFixedPoints.Scalars Coefficient (Direction X)}
    (ha : extract X Coefficient d v = TrivSqZeroExt.map
      (LinearMap.proj d : (Direction X → Coefficient) →ₗ[Coefficient] Coefficient) a) :
    v 0 = representative X Coefficient a 0 := by
  rw [← project_mk X Coefficient d hb] at ha
  have e := congrArg TrivSqZeroExt.fst ha
  rwa [fst_project, GiventalNovikovGraphAction.coeffAt_project, TrivSqZeroExt.fst_map,
    ← representative_zero] at e

variable {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z ψ U N)

include hb native H in
/-- At curve zero every flat state enters by its toric restriction. The
realization of the four elliptic strata gives the full class before integration. -/
theorem elliptic_zero (h₀ : 0 ∈ X.effective.bounded E) (a : Index X → Coefficient) :
    f.surfaceClass jet 0 h₀ 1 Z (fun _ i ↦ NovikovSeries.C X.effective (a i)) =
      EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions *ᵥ a) := by
  have hP : P.map (augmentation X.effective) = (request X).restrictions := by
    refine Eq.trans ?_ (PrimitiveNovikovWindow.forward_classical X)
    funext i j
    exact zero_representative X d hb (congrFun (congrFun native.basis i) j)
  have he : (fun i ↦ h i 0) = (request X).euler :=
    (funext fun i ↦ zero_representative X d hb (native.reciprocal i)).trans
      (PrimitiveNovikovWindow.euler_classical X)
  have hR : ∀ n ≤ 2, (fun i j ↦ R n i j 0) =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) n := by
    intro n hn
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · exact (jet.classical X.effective).normalized.trans
        (ClassicalBernoulliLoop.certifiedJet X 2).normalized.symm
    · refine Eq.trans ?_ (PrimitiveNovikovWindow.loop_classical_two X 1 hn)
      funext i j
      exact zero_representative X d hb (congrFun (congrFun native.linear i) j)
    · refine Eq.trans ?_ (PrimitiveNovikovWindow.loop_classical_two X 2 hn)
      funext i j
      exact zero_representative X d hb (congrFun (congrFun native.second i) j)
  rw [surfaceClass_zero, hP]
  simp only [NovikovSeries.coeff_C_zero]
  refine (PrimitiveNovikovWindow.graphClass_of_loop_agree X stableArity (by decide) Z
    (jet.classical X.effective) (ClassicalBernoulliLoop.certifiedJet X 2)
    (ClassicalBernoulliLoop.certifiedJet X 1) he hR _).trans ?_
  exact EllipticPacketClassical.graphClass_eq_classValue X 1 _ U N ψ le_rfl Z
    H.fundamental H.kappa H.cotangent H.loop

end AxiomaticGW.GKM.GeneratorProjection

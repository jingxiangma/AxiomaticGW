/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticCoverComparison
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticDescendant
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticPrimary
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticZero

/-! # One-marked elliptic comparison in a larger energy window

The primary and both adjacent tail terms are evaluated at the coefficients
of the submitted packet. This includes a generator sharing its energy with
a decomposable curve.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)
open PrimitiveNovikovWindow (EllipticRealization)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z ψ U N) (L : EllipticCoverStabilization.Laws U ψ)

include native H

/-- Primary comparison on a flat basis column lifted to constant series. -/
theorem elliptic_primary_flat (j : Index X) :
    f.surfaceClass jet (generator X d) hb 1 Z
        (fun _ i ↦ NovikovSeries.C X.effective ((Pi.single j 1 : Index X → Coefficient) i)) =
      PrimitiveElliptic.classValue X d U N ψ 0 ((request X).restrictions.col j) := by
  have hs : (fun i ↦ NovikovSeries.C X.effective
      ((Pi.single j 1 : Index X → Coefficient) i)) =
      Pi.single j (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  rw [hs, elliptic_primary X d hb f jet native j Z ψ U N H]

include L

/-- Equality before integration for every labelled state and every power. -/
theorem elliptic_cover_class (j : Index X) (n : ℕ) :
    ellipticClass X d hb f jet Z ψ (Pi.single j 1) n =
      EllipticCoverFan.classValue X d j U ψ n := by
  have hz := elliptic_zero X d hb f jet native Z ψ U N H (zero_mem_window X)
  match n with
  | 0 =>
    rw [ellipticClass, ellipticTerm, elliptic_primary_flat X d hb f jet native Z ψ U N H j,
      EllipticCoverFan.primary_graph X d j U ψ L Z N H]
  | 1 =>
    rw [ellipticClass, ellipticTerm, ellipticTerm,
      elliptic_primary_flat X d hb f jet native Z ψ U N H j, hz, calibration_column,
      show PrimitiveEllipticAllPowers.column X d 0 j = _ from
        PrimitiveEllipticAllPowers.column_native X d 0 j,
      EllipticCoverFan.first_graph X d j U ψ L Z N H]
  | m + 2 =>
    rw [ellipticClass, ellipticTerm, ellipticTerm, hz, hz, calibration_column,
      calibration_column X (m+1), EllipticCoverFan.higher_packet X d j U ψ L Z N H]
    simp only [PrimitiveNovikovWindow.ellipticHigherClass,
      EllipticPacketClassical.surfaceClass_zero_eq_classValue X U N ψ _ Z
        H.fundamental H.kappa H.cotangent H.loop, NovikovSeries.coeff_C_zero]

/-- The packet's bounded descendant recursion integrates the same fan. -/
theorem elliptic_cover (j : Index X) (n : ℕ) :
    PacketDescendant.descendant f jet stableArity Z ψ I (calibration X) (by decide)
        (generator X d) hb (fun _ ↦ n) (fun _ ↦ Pi.single j 1) =
      I.integrate 1 _ stableArity (EllipticCoverFan.classValue X d j U ψ n) := by
  rw [← integrate_elliptic, elliptic_cover_class X d hb f jet native Z ψ U N H L]

end AxiomaticGW.GKM.GeneratorProjection

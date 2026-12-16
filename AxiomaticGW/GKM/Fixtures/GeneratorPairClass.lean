/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassDetection
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketClass
public import AxiomaticGW.GKM.Fixtures.GeneratorPairComparison

/-! # Full elliptic pair classes from any native generator projection

The two ordinary cotangent tests miss the rational-tail component. Its
separate wall sum completes the comparison modulo degree two. Detection by
integration in that degree then identifies the classes before integration,
including both possible calibrated tails.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairStabilization (stable)
open EllipticPairHodge (classValue)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include native L hL

open EllipticPairClassDetection

/-- The missing rational-tail component agrees before any use of detection. -/
theorem packet_fan_residual (j l : Index X) :
    residual G.irr (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
      ![Pi.single j 1, Pi.single l 1]) =
    residual G.irr (classValue X G.forget G.sep G.psi H d j l 0 0) := by
  let test := residual G.irr
  let x := test (EllipticPairHodge.attach G.sep G.psi 0 0 1)
  have D := EllipticPairClassicalComparison.Realization.of_operations G
  have fan := EllipticPairTailFan.apply_classValue X G.forget G.sep G.irr G.psi H L hL test x
    (residual_one _) (residual_hodge _) (residual_top _) (residual_psi L) (residual_kappa L)
    rfl d j l
  rw [EllipticPairTailTrace.walls] at fan
  exact (packet_pair_tail X d hb f jet native Z D j l test x (residual_one _) (residual_hodge _)
    (residual_top _) (residual_psi L) (residual_kappa L) rfl).trans fan.symm

variable (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)

include ops detect

/-- At any generator retained by the packet, the two ordered primary
insertions give exactly the stabilized sum over the oriented fan. -/
theorem packet_fan_class (j l : Index X) :
    EllipticPairHodge.packetClass X f jet Z (generator X d) hb ![Pi.single j 1, Pi.single l 1] =
      classValue X G.forget G.sep G.psi H d j l 0 0 := by
  exact eq_of_tests L detect _ _ (packet_fan_residual X d hb f jet native G L H hL j l)
    (congrArg (G.integration.integrate 1 _ stable)
      (packet_fan_top X d hb f jet native H L Z G.elliptic_one j l 2 0 rfl))
    (packet_fan_psi X d hb f jet native G L H hL j l 0)
    (packet_fan_integral X d hb f jet native G L H hL ops j l)

/-- Both ordered tails use the class-zero tensor of this same packet.
Each correction is raised by the native two-point calibration. -/
theorem elliptic_pair_class (h₀ : 0 ∈ X.effective.bounded E) (j l : Index X) (a b : ℕ) :
    EllipticPairHodge.packetDescendantClass X f jet Z G.psi h₀ (by decide)
        (generator X d) hb (calibration X) a b (Pi.single j 1) (Pi.single l 1) =
      classValue X G.forget G.sep G.psi H d j l a b := by
  refine EllipticPairHodge.packet_class X _ _ _ _ H L d j l a b f jet Z h₀ (by decide)
    hb (calibration X) (fun _ ↦ packet_fan_class X d hb f jet native G L H hL ops detect j l) ?_
    (fun k _ _ ↦ calibration_column X k d j) (fun k _ _ ↦ calibration_column X k d l)
  intro _ i
  rw [packet_zero_class X d hb f jet native G L H hL ops detect]
  simp only [Matrix.mulVec_single_one]

end AxiomaticGW.GKM.GeneratorProjection

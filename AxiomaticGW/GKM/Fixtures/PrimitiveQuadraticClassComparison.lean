/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassDetection
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailWalls
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTail

/-! # The elliptic primary packet equals its full oriented fan class

The cotangent tests leave a separating divisor undetermined. The
comparison modulo the fundamental class, Hodge line and top degree
computes that missing contribution from both constructions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairStabilization (stable)
open BlowupQuantumIdempotents (Index)
open EllipticPairHodge (packetClass classValue attach)
open EllipticPairClassDetection

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include L hL

/-- Equality of the untested divisor component. No assumption of a
one-dimensional top degree is used in the divisor comparison. -/
theorem packet_fan_residual (d : Fin (count X)) (j l : Index X) :
    residual G.irr (packetClass X (frame X) (certified_two X) Z (curve X d)
      (curve_mem X d) ![Pi.single j 1, Pi.single l 1]) =
    residual G.irr (classValue X G.forget G.sep G.psi H (direction X d) j l 0 0) := by
  let T := residual G.irr
  let x := T (attach G.sep G.psi 0 0 1)
  have R := EllipticPairClassicalComparison.Realization.of_operations G
  have fan := EllipticPairTailFan.apply_classValue X G.forget G.sep G.irr G.psi H L hL T x
    (residual_one _) (residual_hodge _) (residual_top _) (residual_psi L) (residual_kappa L)
    rfl (direction X d) j l
  rw [EllipticPairTailTrace.walls] at fan
  exact (packet_pair_tail X Z R d j l T x (residual_one _) (residual_hodge _)
    (residual_top _) (residual_psi L) (residual_kappa L) rfl).trans fan.symm

/-- Equality before integration at a primitive coefficient, with both
input labels in the toric basis. Detection is required only in degree two. -/
theorem packet_fan_class (R : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (d : Fin (count X)) (j l : Index X) :
    packetClass X (frame X) (certified_two X) Z (curve X d)
      (curve_mem X d) ![Pi.single j 1, Pi.single l 1] =
    classValue X G.forget G.sep G.psi H (direction X d) j l 0 0 := by
  refine eq_of_tests L detect _ _ (packet_fan_residual X G L H hL d j l) ?_
    (packet_fan_psi X H L hL Z d j l
      (EllipticPairClassicalComparison.Realization.of_operations G) 0) ?_
  · exact congrArg (G.integration.integrate 1 _ stable)
      (packet_fan_top X H L Z d j l G.elliptic_one 2 0 rfl)
  · rw [packet_pair_integral X G L R, EllipticPairPrimaryIntegral.integral X _ _ _ _ H
      L hL, EllipticPairQuadraticTrace.walls]

end AxiomaticGW.GKM.PrimitiveNovikovWindow

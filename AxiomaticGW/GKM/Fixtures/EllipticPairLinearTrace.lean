/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration

/-! # Two expressions for a single cotangent test on the elliptic primary

The first uses the linear loop and displacement of the two input vectors.
The second retains the fixed moving-edge sign and the outgoing flag at
each choice of elliptic endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairLinearTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan PrimitiveCalibrationEdges
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

/-- The difference of the translation and both legs, plus the moving loop. -/
def value : Coefficient :=
  ((∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X d i k *
    ((A i - A k) * B i + (B i - B k) * A i)) +
    12 * ∑ i, EllipticClassicalDiagonal.diagonal X i *
      (PrimitiveElliptic.moving X d A i * B i + PrimitiveElliptic.moving X d B i * A i)) / 24

/-- A labelled orientation of one invariant curve in the localization fan. -/
def wall (z : Fin 3 × Bool) : Coefficient :=
  let p := elliptic X (z.1, z.2, false, false)
  let q := opposite X (z.1, z.2, false, false)
  let w := if z.2 then -tangent X z.1 else tangent X z.1
  let E := (presentation X).weights d z.1 * tangent X z.1
  E * ((request X).euler p / w ^ 2 - (request X).tangentSum p / w) *
    ((A q - A p) * B p + (B q - B p) * A p) / 24

end AxiomaticGW.GKM.EllipticPairLinearTrace

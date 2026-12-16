/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration

/-! # The rational-tail coefficient on the two-marked elliptic space

Subtract the value at the other endpoint on each insertion. Their
product is insensitive to reversing both differences. The oriented
Euler factor still comes from the elliptic endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTailTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan PrimitiveCalibrationEdges
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

/-- The part of the divisor trace detected by a test killing the Hodge class. -/
def value : Coefficient :=
  ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X d i k * ((A i - A k) * (B i - B k))

/-- Contribution of one orientation of an invariant wall. -/
def wall (z : Fin 3 × Bool) : Coefficient :=
  let p := elliptic X (z.1, z.2, false, false)
  let q := opposite X (z.1, z.2, false, false)
  let w := if z.2 then -tangent X z.1 else tangent X z.1
  let E := (presentation X).weights d z.1 * tangent X z.1
  (-E) * (request X).euler p / w ^ 2 * ((A p - A q) * (B p - B q))

end AxiomaticGW.GKM.EllipticPairTailTrace

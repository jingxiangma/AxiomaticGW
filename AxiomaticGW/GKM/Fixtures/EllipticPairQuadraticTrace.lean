/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop

/-! # Two expressions for the integrated elliptic primary

We compare the quadratic graph contraction to the sum over oriented moving
edges after taking the first positive Novikov coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairQuadraticTrace

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticPairFan PrimitiveCalibrationEdges
open BlowupQuantumIdempotents (Index Direction)

/-- The nineteen strata grouped by vertex, with the common factor 24 cleared.
Here `L` is the linear loop and `C` the negative quadratic inverse coefficient. -/
def contraction {K ι : Type*} [CommRing K] [Fintype ι] (L C : Matrix ι ι K)
    (A B : ι → K) : K :=
  ∑ i,
    let t := ∑ j, L i j
    let a := -∑ j, L i j * A j
    let b := -∑ j, L i j * B j
    let u := -∑ j, C i j * A j
    let v := -∑ j, C i j * B j
    ((∑ j, C i j) + 2 * t ^ 2) * A i * B i + 2 * t * (a * B i + b * A i) +
      u * B i + v * A i + a * b + 12 * L i i * (t * A i * B i + a * B i + b * A i) +
      24 * C i i * A i * B i + ∑ j, ((t * L i j + C i j) * A j * B j +
        12 * (L i i * L i j * A j * B j + L i j * L j i * A i * B j))

variable (X : SurfaceTarget) (d : Direction X) (A B : Index X → Coefficient)

/-- The two displacements paired against the quadratic and diagonal corrections. -/
def value : Coefficient :=
  (∑ i, ∑ k, (PrimitiveTaylorTranslation.offDiagonal X d 2 i k +
    12 * EllipticClassicalDiagonal.diagonal X i * PrimitiveLoopTranslation.offDiagonal X d i k) *
    ((A i - A k) * (B i - B k))) / 24

/-- A labelled orientation of one invariant curve in the localization fan. -/
def wall (z : Fin 3 × Bool) : Coefficient :=
  let p := elliptic X (z.1, z.2, false, false)
  let q := opposite X (z.1, z.2, false, false)
  let w := if z.2 then -tangent X z.1 else tangent X z.1
  let E := (presentation X).weights d z.1 * tangent X z.1
  (-E) * ((request X).euler p / w ^ 3 - (request X).tangentSum p / w ^ 2) *
    ((A p - A q) * (B p - B q)) / 24

end AxiomaticGW.GKM.EllipticPairQuadraticTrace

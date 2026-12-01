/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EquivariantCalibrationReplay

/-! # Degree-zero elliptic one-marked degrees in the localized fixed-point frame -/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticClassicalReplay
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
noncomputable section

/-- The linear Hodge term of the surface tangent Euler class integrated on M̄₁,₁. -/
def primary (X : SurfaceTarget) (a : Index X → Coefficient) : Coefficient :=
  -(∑ i, a i * ((request X).tangentSum i / (request X).euler i)) / 24

/-- A marked cotangent insertion integrates the degree-zero elliptic trace. -/
def cotangent (X : SurfaceTarget) (a : Index X → Coefficient) : Coefficient :=
  (∑ i, a i) / 24

end
end AxiomaticGW.GKM.EllipticClassicalReplay

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicDivisors
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryHigher

/-! # Cubic weights of the separating exceptional double

The unmarked side has dimension one. Each row is the divisor tensor
product plus the terms of degree two on the marked side alone.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicWeights

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedSepCubicDivisors (markedRow unmarkedRow cross)

/-- Marked top classes. Arguments are the coefficients of κ₂, κ₁ times
the node cotangent, the three cotangent monomials (node first), then
12λ times κ₁ and the two cotangents. -/
def top (a k n m o b c d : Coefficient) : Fin 49 → Coefficient :=
  Pi.single 10 a + Pi.single 11 b + Pi.single 13 (d - b) + Pi.single 14 (k + c - b) +
  Pi.single 17 (o - d) + Pi.single 18 (m - c - d) + Pi.single 19 (n - c) +
  Pi.single 20 b + Pi.single 35 (b / 2) + Pi.single 38 (d / 2) + Pi.single 39 (c / 2)

/-- The trivalent center in slot 11 carries no positive decoration.
Both elliptic leaves therefore carry the same three possible divisors. -/
def center (q v : Coefficient) : Fin 49 → Coefficient :=
  Pi.single 20 q + Pi.single 21 (-v - q) + Pi.single 42 (q / 2)

/-- Cubic columns of slots 7–12 before the scalar localization amplitudes. -/
def coeff (r : Bool) : Fin 6 → Fin 49 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let t := transverse r
  let u := transverse (!r)
  let v := w⁻¹
  let p := -(u / (w * t)) / 12
  let q := t / (w * u) / 12
  ![cross (markedRow p 0 (2*v) 0 0) (unmarkedRow q 0 (-2*v)) +
      top 0 0 (4*v^2) 0 0 0 (2*v*p) 0,
    cross (markedRow p 0 v 0 0) (unmarkedRow (-2*v*q) (v^2) (2*v^2)) +
      top 0 0 (-2*v^3) 0 0 0 (-2*v^2*p) 0,
    cross (markedRow (-3*v*q) (v^2) (3*v^2) 0 0) (unmarkedRow p 0 v) +
      top (-v^3) (-v^3) (-3*v^3) 0 0 (v^2*q) (3*v^2*q) 0,
    cross (markedRow q 0 (-v) (-v) 0) (unmarkedRow p 0 v) +
      top 0 0 (v^2) (v^2) (v^2) 0 (-v*q) (-v*q),
    cross (markedRow 0 0 0 0 1) (unmarkedRow q 0 (-v)) + center q v,
    cross (markedRow q 0 (-v) 0 0) (unmarkedRow q 0 (-v)) +
      top 0 0 (v^2) 0 0 0 (-v*q) 0]

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicWeights

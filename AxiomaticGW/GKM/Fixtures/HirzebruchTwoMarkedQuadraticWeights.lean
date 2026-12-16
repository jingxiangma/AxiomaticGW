/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EquivariantCoefficients
public import Mathlib.Data.Fin.VecNotation

/-! # Common coordinates for the two marked quadratic computations at 2E

Write the numerators in the symmetric character basis x²+y² and xy.
The order is that of the seventeen original boundary-square columns. The
table is a proposed normal form, checked separately against the packet
and the oriented fixed-locus calculation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedQuadraticWeights

open EquivariantCoefficients (Coefficient x y)

/-- Only the unit and exceptional coordinates restrict nontrivially to
this wall. The marked exceptional coordinate has the extra factor x+y. -/
def weights (a : Fin 4 → Coefficient) (d : Fin 17) : Coefficient :=
  let s := x^2 + y^2
  let v := x * y
  let b := (x+y) * a 2
  let c := a 0
  ![(4032 * s + 12672 * v) * c + (2880 * s + 9792 * v) * b,
    (-588 * s - 248 * v) * c + (-572 * s + 72 * v) * b,
    (1176 * s + 496 * v) * c + (-8 * s + 816 * v) * b,
    (-4620 * s - 12920 * v) * c + (4 * s - 4920 * v) * b,
    (-216 * s + 1040 * v) * c + (8 * s + 912 * v) * b,
    (216 * s - 1040 * v) * c + (-8 * s + 48 * v) * b,
    (204 * s - 136 * v) * c + (-4 * s - 6024 * v) * b,
    (-204 * s + 136 * v) * c + (4 * s - 312 * v) * b,
    (-216 * s + 1040 * v) * c + (-88 * s - 240 * v) * b,
    (204 * s - 136 * v) * c + (92 * s + 5496 * v) * b,
    (-12 * s + 136 * v) * c + (4 * s + 24 * v) * b,
    (12 * s - 520 * v) * c + (-4 * s - 552 * v) * b,
    (12 * s - 136 * v) * c + (-4 * s - 120 * v) * b,
    (-12 * s + 520 * v) * c + (4 * s - 24 * v) * b,
    (-108 * s - 248 * v) * c + (-44 * s - 168 * v) * b,
    (-108 * s - 248 * v) * c + (4 * s - 168 * v) * b,
    (-3 * s - 14 * v) * c + (1 * s - 6 * v) * b] d /
    (1152 * (x-y)^4)

end AxiomaticGW.GKM.HirzebruchTwoMarkedQuadraticWeights

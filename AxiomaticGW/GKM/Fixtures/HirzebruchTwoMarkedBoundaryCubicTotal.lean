/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicCorrection
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights

/-! # Cubic contribution of the sixteen marked boundary loci

Use the ordered columns after restoring the two elliptic quadratic
relations. Only then sum both orientations with the original marking.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryCubicTotal

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant wallWeight transverse)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedBoundaryWeights (constants marking weights)
open HirzebruchTwoMarkedSepCubicDivisors (markedRow unmarkedRow cross)
open HirzebruchTwoMarkedSepCubicFrame (pairColumn)

/-- The final two slots are the two placements on the parallel cycle. -/
def coeff (r : Bool) (i : Fin 8) (d : Fin 49) : Coefficient :=
  Fin.addCases (fun k : Fin 6 ↦ HirzebruchTwoMarkedSepCubicCorrection.fullCoeff r k d)
    (fun k : Fin 2 ↦ HirzebruchTwoMarkedLoopCubicCorrection.fullCoeff r k d) i

/-- Sum over the boundary loci with the original marked restrictions. -/
def total (r : Bool) (a : Fin 4 → Coefficient) (d : Fin 49) : Coefficient :=
  ∑ i : Fin 8, (graphConstant r (incidence r (i.natAdd 7)) *
    ∑ j, SurfaceFrames.OneBlowup.request.restrictions (image r (i.natAdd 7)) j * a j) *
    coeff r i d

/-- The two orientations have a common denominator after addition. -/
def combined (a : Fin 4 → Coefficient) (d : Fin 49) : Coefficient :=
  let b := (x + y) * a 0
  let s := x ^ 4 + y ^ 4
  let t := x ^ 3 * y + x * y ^ 3
  let u := x ^ 2 * y ^ 2
  let w := x ^ 5 * y + x * y ^ 5
  let z := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4
  let p := x ^ 3 * y ^ 3
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    (-188 * t + 156 * u) * b +
      (-96 * w - 100 * z - 48 * p) * a 2,
    (188 * t - 156 * u) * b +
      (196 * z + 48 * p) * a 2,
    (668 * t + 1044 * u) * b +
      (480 * w + 772 * z + 2256 * p) * a 2,
    (-1152 * u) * b +
      (-1152 * z) * a 2,
    (8 * s + 2 * t + 94 * u) * b +
      (12 * w + 6 * z + 192 * p) * a 2,
    (668 * t + 1044 * u) * b +
      (96 * w + 1828 * z + 912 * p) * a 2,
    (-16 * s - 4 * t - 188 * u) * b +
      (-24 * w - 108 * z - 192 * p) * a 2,
    (-16 * s - 580 * t - 1292 * u) * b +
      (-24 * w - 1836 * z - 1248 * p) * a 2,
    (-668 * t - 1044 * u) * b +
      (-772 * z - 3216 * p) * a 2,
    (-1148 * t - 31620 * u) * b +
      (-480 * w - 15748 * z - 35376 * p) * a 2,
    (8 * s + 2 * t + 1246 * u) * b +
      (12 * w + 102 * z + 2304 * p) * a 2,
    (16 * s + 580 * t + 1292 * u) * b +
      (24 * w + 780 * z + 3360 * p) * a 2,
    (8 * s + 578 * t + 32878 * u) * b +
      (12 * w + 16230 * z + 35616 * p) * a 2,
    (16 * s - 88 * t + 248 * u) * b +
      (24 * w + 8 * z + 144 * p) * a 2,
    (-8 * s + 570 * t - 1258 * u) * b +
      (-12 * w + 574 * z - 1392 * p) * a 2,
    0,
    (1 * t - 1 * u) * b +
      (1 * z) * a 2,
    (-4 * t - 44 * u) * b +
      (-4 * z - 96 * p) * a 2,
    (-2 * t + 2 * u) * b +
      (-2 * z) * a 2,
    (2 * t + 622 * u) * b +
      (578 * z + 96 * p) * a 2,
    (2 * t + 334 * u) * b +
      (290 * z + 96 * p) * a 2,
    (4 * t + 44 * u) * b +
      (4 * z + 96 * p) * a 2,
    (1 * t - 1 * u) * b +
      (1 * z) * a 2,
    (4 * t + 44 * u) * b +
      (52 * z) * a 2,
    (-6 * t - 1290 * u) * b +
      (-102 * z - 2400 * p) * a 2,
    (-44 * t + 28 * u) * b +
      (-48 * w - 24 * p) * a 2,
    (44 * t - 28 * u) * b +
      (48 * z + 24 * p) * a 2,
    (285 * t - 5 * u) * b +
      (240 * w + 337 * z - 24 * p) * a 2,
    (8 * s + 4 * t + 44 * u) * b +
      (12 * w + 8 * z + 96 * p) * a 2,
    (-44 * t + 28 * u) * b +
      (-48 * z - 24 * p) * a 2,
    (-8 * s - 6 * t - 42 * u) * b +
      (-12 * w - 10 * z - 96 * p) * a 2,
    (-8 * s - 4 * t - 44 * u) * b +
      (-12 * w - 56 * z) * a 2,
    (-8 * s - 291 * t - 21 * u) * b +
      (-12 * w - 343 * z - 528 * p) * a 2,
    (285 * t - 5 * u) * b +
      (337 * z + 456 * p) * a 2,
    (8 * s + 6 * t + 42 * u) * b +
      (12 * w + 58 * z) * a 2,
    (8 * s + 6 * t + 26 * u) * b +
      (12 * w + 54 * z - 24 * p) * a 2,
    (1 * t - 1 * u) * b +
      (1 * z) * a 2,
    (-3 * t - 21 * u) * b +
      (-3 * z - 48 * p) * a 2,
    (-1 * t + 1 * u) * b +
      (-1 * z) * a 2,
    (3 * t + 21 * u) * b +
      (27 * z) * a 2,
    (3 * t - 11 * u) * b +
      (1 * z - 12 * p) * a 2,
    (2 * t - 2 * u) * b +
      (2 * z) * a 2] d / (1152 * x * y * (x - y) ^ 6)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
-- Reduce the ordered cut sums once, then normalize the 49 rational coordinates.
/-- Combining both orientations after the two quadratic Hodge corrections. -/
theorem sum_eq (a : Fin 4 → Coefficient) (d : Fin 49) :
    (∑ r, total r a d) = combined a d := by
  simp only [Fintype.sum_bool, total, Fin.sum_univ_add (a := 6) (b := 2),
    coeff, Fin.addCases_left, Fin.addCases_right, constants, marking]
  simp +decide only [weights, transverse, wallWeight, Units.val_mk0, Bool.not_true,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Fin.reduceNatAdd, Matrix.cons_val, Bool.not_false, Matrix.cons_val', Pi.add_apply,
    Matrix.cons_val_fin_one, Fin.reduceCastAdd, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, Matrix.cons_val_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
    HirzebruchTwoMarkedSepCubicCorrection.fullCoeff,
    HirzebruchTwoMarkedSepCubicCorrection.factor, HirzebruchTwoMarkedSepCubicCorrection.residual,
    HirzebruchTwoMarkedSepCubicWeights.coeff, HirzebruchTwoMarkedSepCubicWeights.top,
    HirzebruchTwoMarkedSepCubicWeights.center, cross, markedRow, unmarkedRow, pairColumn,
    HirzebruchTwoMarkedLoopCubicCorrection.fullCoeff,
    HirzebruchTwoMarkedLoopCubicCorrection.residual,
    HirzebruchTwoMarkedLoopCubicWeights.coeff, Pi.single_apply, Fin.sum_univ_succ]
  fin_cases d <;> simp +decide [combined] <;>
    simp only [← neg_sub x y] <;> field_simp [x_sub_y_ne_zero, x_ne_zero, y_ne_zero] <;> ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryCubicTotal

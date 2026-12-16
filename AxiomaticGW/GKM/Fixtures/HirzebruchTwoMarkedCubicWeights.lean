/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EquivariantCoefficients
public import Mathlib.Data.Fin.VecNotation

/-! # Common rational coordinates for the marked cubic class at 2E

The proposed numerator is symmetric in the two characters. The unit
coefficient has degree five and the exceptional coefficient degree six.
Column order agrees with the original forty-nine marked cubic graphs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedCubicWeights

open EquivariantCoefficients (Coefficient x y)

/-- Proposed weights before any reduction to a basis in cohomology. -/
def weights (a : Fin 4 → Coefficient) (d : Fin 49) : Coefficient :=
  let b := (x + y) * a 0
  let s := x ^ 4 + y ^ 4
  let t := x ^ 3 * y + x * y ^ 3
  let u := x ^ 2 * y ^ 2
  let v := x ^ 6 + y ^ 6
  let w := x ^ 5 * y + x * y ^ 5
  let z := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4
  let p := x ^ 3 * y ^ 3
  ![(-1728 * s - 2273472 * t - 945792 * u) * b +
      (576 * v - 2078784 * w - 3402432 * z - 31104 * p) * a 2,
    (207360 * t - 17280 * u) * b +
      (207360 * w + 43200 * z + 293760 * p) * a 2,
    (60 * s - 2600 * t - 6040 * u) * b +
      (-20 * v + 120 * w - 11940 * z + 1440 * p) * a 2,
    (-207360 * t + 17280 * u) * b +
      (-250560 * z - 293760 * p) * a 2,
    (-180 * s + 7800 * t + 18120 * u) * b +
      (60 * v + 1800 * w + 15660 * z + 31680 * p) * a 2,
    (180 * s - 215160 * t - 840 * u) * b +
      (-60 * v - 3960 * w - 332460 * z - 188640 * p) * a 2,
    (1668 * s + 2483432 * t + 934552 * u) * b +
      (-556 * v + 7224 * w + 2694372 * z + 6407424 * p) * a 2,
    (360 * s - 44400 * t + 21360 * u) * b +
      (-120 * v - 16560 * w - 48600 * z - 2880 * p) * a 2,
    (-360 * s + 44400 * t - 21360 * u) * b +
      (120 * v + 3600 * w + 42840 * z + 40320 * p) * a 2,
    (-180 * s + 123000 * t + 185160 * u) * b +
      (60 * v + 86040 * w + 142380 * z + 404640 * p) * a 2,
    (-17280 * u) * b +
      (-164160 * z + 293760 * p) * a 2,
    (1620 * s - 4920 * t + 13560 * u) * b +
      (-60 * v + 2520 * w - 14220 * z + 37440 * p) * a 2,
    (-180 * s + 123000 * t + 185160 * u) * b +
      (60 * v + 16920 * w + 332460 * z + 162720 * p) * a 2,
    (-3240 * s + 9840 * t - 27120 * u) * b +
      (120 * v - 720 * w - 11880 * z - 2880 * p) * a 2,
    (-3060 * s - 101640 * t - 235320 * u) * b +
      (60 * v - 4680 * w - 327060 * z - 226080 * p) * a 2,
    (180 * s - 123000 * t - 185160 * u) * b +
      (-60 * v - 1800 * w - 139500 * z - 578880 * p) * a 2,
    (1848 * s - 214288 * t - 5678768 * u) * b +
      (-616 * v - 80976 * w - 2853768 * z - 6336576 * p) * a 2,
    (1620 * s - 4920 * t + 30840 * u) * b +
      (-60 * v - 1800 * w - 103500 * z + 259200 * p) * a 2,
    (3060 * s + 101640 * t + 235320 * u) * b +
      (-60 * v + 2520 * w + 139860 * z + 604800 * p) * a 2,
    (-228 * s + 111448 * t + 5905448 * u) * b +
      (556 * v - 2904 * w + 2940348 * z + 6379776 * p) * a 2,
    (3240 * s - 21360 * t + 50160 * u) * b +
      (-120 * v + 5040 * w - 5400 * z + 28800 * p) * a 2,
    (-1620 * s + 102840 * t - 226680 * u) * b +
      (60 * v - 2520 * w + 103500 * z - 250560 * p) * a 2,
    (95040 * u) * b +
      (21600 * z + 146880 * p) * a 2,
    (90 * s - 2460 * t - 1860 * u) * b +
      (-30 * v + 180 * w - 7470 * z + 1440 * p) * a 2,
    (-180 * s + 2040 * t - 10680 * u) * b +
      (60 * v - 360 * w + 2700 * z - 18720 * p) * a 2,
    (-180 * s + 4920 * t + 3720 * u) * b +
      (60 * v + 1800 * w + 3420 * z + 15840 * p) * a 2,
    (-1668 * s + 7768 * t + 99368 * u) * b +
      (556 * v - 5064 * w + 122988 * z - 13824 * p) * a 2,
    (924 * s - 3464 * t + 66536 * u) * b +
      (-308 * v + 2712 * w + 42636 * z + 32832 * p) * a 2,
    (180 * s - 2040 * t + 10680 * u) * b +
      (-60 * v - 1800 * w + 180 * z + 17280 * p) * a 2,
    (90 * s - 2460 * t - 96900 * u) * b +
      (-30 * v - 1980 * w - 60750 * z - 77760 * p) * a 2,
    (180 * s - 2040 * t + 10680 * u) * b +
      (-60 * v + 360 * w + 5940 * z + 1440 * p) * a 2,
    (-180 * s - 840 * t - 232440 * u) * b +
      (60 * v - 360 * w - 18180 * z - 432000 * p) * a 2,
    (180 * s - 10680 * t + 7800 * u) * b +
      (-60 * v - 8280 * w - 3420 * z - 2880 * p) * a 2,
    (-180 * s + 10680 * t - 7800 * u) * b +
      (60 * v + 1800 * w + 9180 * z + 4320 * p) * a 2,
    (-90 * s + 51420 * t - 1020 * u) * b +
      (30 * v + 43020 * w + 60750 * z - 4320 * p) * a 2,
    (1620 * s - 2040 * t + 10680 * u) * b +
      (-60 * v + 2520 * w - 1980 * z + 18720 * p) * a 2,
    (180 * s - 10680 * t + 7800 * u) * b +
      (-60 * v + 360 * w - 12060 * z - 2880 * p) * a 2,
    (-1620 * s - 840 * t - 7800 * u) * b +
      (60 * v - 2520 * w - 1620 * z - 17280 * p) * a 2,
    (-1620 * s + 2040 * t - 10680 * u) * b +
      (60 * v - 360 * w - 9540 * z) * a 2,
    (-1530 * s - 52260 * t - 3900 * u) * b +
      (30 * v - 2340 * w - 61650 * z - 95040 * p) * a 2,
    (-90 * s + 51420 * t - 1020 * u) * b +
      (30 * v - 180 * w + 60750 * z + 82080 * p) * a 2,
    (1620 * s + 840 * t + 7800 * u) * b +
      (-60 * v + 2520 * w + 10260 * z) * a 2,
    (1620 * s + 840 * t + 4920 * u) * b +
      (-60 * v + 2520 * w + 9540 * z - 4320 * p) * a 2,
    (45 * s - 510 * t + 510 * u) * b +
      (-15 * v + 90 * w - 675 * z + 360 * p) * a 2,
    (-90 * s - 420 * t - 3900 * u) * b +
      (30 * v - 180 * w - 450 * z - 8640 * p) * a 2,
    (-45 * s + 510 * t - 510 * u) * b +
      (15 * v + 450 * w - 45 * z) * a 2,
    (90 * s + 420 * t + 3900 * u) * b +
      (-30 * v + 180 * w + 4770 * z) * a 2,
    (90 * s + 420 * t - 1860 * u) * b +
      (-30 * v + 180 * w + 90 * z - 2160 * p) * a 2,
    (60 * s + 280 * t - 280 * u) * b +
      (-20 * v + 120 * w + 300 * z) * a 2] d / (207360 * x * y * (x - y) ^ 6)

end AxiomaticGW.GKM.HirzebruchTwoMarkedCubicWeights

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second.Batch8

/-! # Certified degree-2 components of the strict-line pair squares -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
open GenusTwoSecondUnitPairs.TwoBlowupComponents
namespace Second

set_option maxRecDepth 65536

/-- Every stored entry agrees with the preceding cotangent equation. -/
theorem accepted (j : Fin 236) : values j = stagedValue previous.value (key j) := by
  have joined : ∀ i : Fin 236, equationAt (0 + i.val) := by
    apply followedBy (P := equationAt) (start := 0) (size := 32) (tail := 204) batch0
    apply followedBy (P := equationAt) (start := 32) (size := 32) (tail := 172) batch32
    apply followedBy (P := equationAt) (start := 64) (size := 32) (tail := 140) batch64
    apply followedBy (P := equationAt) (start := 96) (size := 32) (tail := 108) batch96
    apply followedBy (P := equationAt) (start := 128) (size := 32) (tail := 76) batch128
    apply followedBy (P := equationAt) (start := 160) (size := 32) (tail := 44) batch160
    apply followedBy (P := equationAt) (start := 192) (size := 32) (tail := 12) batch192
    exact batch224
  have hj : Fin.ofNat 236 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [equationAt, Nat.zero_add, hj] using joined j

/-- Hash buckets for these keys. Acceptance still requires full curve and marking equality. -/
def indices (s : ℕ) : List (Fin 236) :=
  let buckets : Array (List (Fin 236)) :=
    #[[14, 165, 227], [2, 17, 110, 119], [30, 90, 146, 171, 173, 195],
      [6, 22, 71, 127, 167, 203], [4, 24, 43, 80, 153, 158, 212, 226],
      [29, 33, 148, 204, 213], [45, 53, 139, 164, 180, 186, 219],
      [19, 54, 94, 161, 232], [32, 65, 74, 143, 191], [8, 58, 86, 135, 207],
      [39, 98, 102, 200], [37, 67, 77, 99, 152, 206], [91, 115, 162],
      [96, 105, 176, 235], [62, 120, 142, 228], [48, 60], [72, 104],
      [44, 69, 81, 168, 182, 196], [13, 25, 111, 154, 214],
      [1, 34, 82, 109, 128, 133, 178, 187, 220], [10, 46, 55, 175, 188],
      [15, 50, 66, 121, 221], [87, 136, 144, 192, 208],
      [28, 88, 125, 147, 184, 198, 201], [40, 100, 157, 210, 225], [84, 116, 172],
      [21, 31, 51, 92, 140, 163, 216], [3, 7, 106, 137, 159, 166, 223, 229], [63, 230],
      [56, 124, 141, 179, 205], [18, 156, 169], [26, 73, 95, 150, 155, 174, 215],
      [23, 35, 112, 233], [5, 47, 129, 189], [36, 76, 103, 118],
      [9, 16, 68, 145, 170, 181, 193, 209], [20, 70, 89, 117, 194],
      [41, 75, 79, 101, 126, 149, 177, 202], [42, 59, 211], [49, 93, 132, 185, 217],
      [38, 52, 78, 107, 218], [12, 64, 122, 138, 160, 183, 197, 231],
      [0, 85, 108, 134], [11, 57, 83, 199], [61, 97, 123, 224], [113, 131, 151, 222],
      [27, 114, 130, 190, 234]]
  (buckets[s]?).getD []

theorem index_complete (j : Fin 236) : j ∈ indices (slot (key j)) := by
  revert j
  decide +kernel

/-- Reuse checked values at this degree while retaining the original fallback everywhere. -/
def backend : CertifiedComponents X := supplement previous 2 fun s ↦
  ((indices s).map fun j ↦ previous.entry (key j) (values j) (accepted j)) ++
    BlowupTwoMixedExceptionalSingletonComponents.SecondPower.candidates s ++
    GenusTwoSecondUnitPairs.TwoBlowupSecondPower.candidates s

end Second
end AxiomaticGW.BlowupTwoDoubleLinePairComponents

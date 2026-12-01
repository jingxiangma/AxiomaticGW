/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Third.Batch3

/-! # Certified degree-3 components of the strict-line pair squares -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
open GenusTwoSecondUnitPairs.TwoBlowupComponents
namespace Third

set_option maxRecDepth 65536

/-- Every stored entry agrees with the preceding cotangent equation. -/
theorem accepted (j : Fin 91) : values j = stagedValue previous.value (key j) := by
  have joined : ∀ i : Fin 91, equationAt (0 + i.val) := by
    apply followedBy (P := equationAt) (start := 0) (size := 32) (tail := 59) batch0
    apply followedBy (P := equationAt) (start := 32) (size := 32) (tail := 27) batch32
    exact batch64
  have hj : Fin.ofNat 91 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [equationAt, Nat.zero_add, hj] using joined j

/-- Hash buckets for these keys. Acceptance still requires full curve and marking equality. -/
def indices (s : ℕ) : List (Fin 91) :=
  let buckets : Array (List (Fin 91)) :=
    #[[75], [9, 66], [1, 42], [15, 50], [20, 71], [11, 39, 45, 57], [18, 63, 89],
      [23, 68, 77], [], [52], [5, 35, 59, 70, 73], [], [85], [25, 76, 81], [28], [],
      [], [0, 21], [83], [27, 31, 90], [30, 41, 64], [14, 78], [], [6, 38, 48], [60],
      [2, 33, 43, 67], [16, 86], [], [47, 54, 56, 72], [], [22, 69], [], [51, 84],
      [7, 34, 65, 74], [4, 58, 79], [], [10, 24, 80], [19, 26, 49, 61], [3, 29, 53],
      [36, 44, 87], [12, 17, 46, 88], [55], [82], [32, 40], [13, 62], [], [8, 37]]
  (buckets[s]?).getD []

theorem index_complete (j : Fin 91) : j ∈ indices (slot (key j)) := by
  revert j
  decide +kernel

/-- Reuse checked values at this degree while retaining the original fallback everywhere. -/
def backend : CertifiedComponents X := supplement previous 3 fun s ↦
  ((indices s).map fun j ↦ previous.entry (key j) (values j) (accepted j)) ++
    BlowupTwoMixedExceptionalSingletonComponents.ThirdPower.candidates s

end Third
end AxiomaticGW.BlowupTwoDoubleLinePairComponents

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineSquareFrame
public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Fourth

/-! # All sixteen full-class two-marked ancestor squares on twice the strict line

Each row records the smooth-square correction and the ten signed decorated boundary
contributions. Equality of rows is checked on each complete class and pair of labels.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineInterior
open SurfaceGenusTwo
open BlowupTwoDoubleLinePairComponents.Fourth (backend)

/-- Distinct signed rows of the original lowered equations. -/
def sourceRow : Fin 4 → Fin 11 → ℚ :=
  ![![0, -775/101088, -175/50544, -23/44928, 41/71604, -7/4212, -31/2106, -749/168480,
      -101/5728320, -1/1664, -7/56160],
    ![0, -155/50544, -35/25272, 0, 205/143208, -7/3744, -31/2592, 0, -101/2291328,
      -1/2080, -1/6240],
    ![0, -155/67392, -35/33696, -23/112320, 41/71604, -35/33696, -31/2808, -749/84240,
      -101/5728320, -1/8320, -1/18720],
    ![0, 0, 0, 0, 41/143208, -7/22464, -31/11232, -749/336960, -101/11456640, 0, -1/56160]]

/-- Corresponding source row of each original full-class ordered power profile. -/
def row : Fin 16 → Fin 4 :=
  ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 2, 2, 3]

/-- Reconstructed leading two-marked ancestor before the proper-class calibration terms. -/
def fullValues : Fin 16 → ℚ :=
  ![-47/1440, -47/1440, -47/1440, -101/5760, -47/1440, -47/1440, -47/1440, -101/5760,
      -47/1440, -47/1440, -47/1440, -101/5760, -139/5760, -139/5760, -139/5760, -29/5760]

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_0 (g : Fin 11) : squarePart backend 0 g = sourceRow (row 0) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_1 (g : Fin 11) : squarePart backend 1 g = sourceRow (row 1) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_2 (g : Fin 11) : squarePart backend 2 g = sourceRow (row 2) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_3 (g : Fin 11) : squarePart backend 3 g = sourceRow (row 3) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_4 (g : Fin 11) : squarePart backend 4 g = sourceRow (row 4) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_5 (g : Fin 11) : squarePart backend 5 g = sourceRow (row 5) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_6 (g : Fin 11) : squarePart backend 6 g = sourceRow (row 6) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_7 (g : Fin 11) : squarePart backend 7 g = sourceRow (row 7) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_8 (g : Fin 11) : squarePart backend 8 g = sourceRow (row 8) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_9 (g : Fin 11) : squarePart backend 9 g = sourceRow (row 9) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_10 (g : Fin 11) : squarePart backend 10 g = sourceRow (row 10) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_11 (g : Fin 11) : squarePart backend 11 g = sourceRow (row 11) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_12 (g : Fin 11) : squarePart backend 12 g = sourceRow (row 12) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_13 (g : Fin 11) : squarePart backend 13 g = sourceRow (row 13) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_14 (g : Fin 11) : squarePart backend 14 g = sourceRow (row 14) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Recompute all eleven full-class decorated gluing contributions.
private theorem source_15 (g : Fin 11) : squarePart backend 15 g = sourceRow (row 15) g := by
  fin_cases g <;> decide +kernel

/-- Direct comparison of all 176 original signed contractions with their recorded rationals. -/
theorem original_part (j : Fin 16) (g : Fin 11) :
    squarePart backend j g = sourceRow (row j) g := by
  fin_cases j
  · exact source_0 g
  · exact source_1 g
  · exact source_2 g
  · exact source_3 g
  · exact source_4 g
  · exact source_5 g
  · exact source_6 g
  · exact source_7 g
  · exact source_8 g
  · exact source_9 g
  · exact source_10 g
  · exact source_11 g
  · exact source_12 g
  · exact source_13 g
  · exact source_14 g
  · exact source_15 g

/-- Full-class ancestor values from the actual shifted-square reconstruction on the blowup. -/
theorem full_accepted (j : Fin 16) :
    ancestorValue low (fullKey j) = fullValues j := by
  rw [square_sum backend]
  refine (Finset.sum_congr rfl (fun g _ ↦ original_part j g)).trans ?_
  exact (by decide +kernel : ∀ k, ∑ g, sourceRow (row k) g = fullValues k) j

end AxiomaticGW.BlowupTwoDoubleLineInterior

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineSquareFrame
public import AxiomaticGW.Surfaces.Fixtures.GenusTwoPrimitiveDivisorProduct

/-! # Proper-class ancestors of the two-marked double strict line

The forty terms in the original mixed calibration lie on the constant curve or on the primitive
strict line. Fifteen use the low-cotangent recursion and six use the primitive two-divisor
formula. The other nineteen retain all eleven signed sources of the pulled square.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineInterior
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceGenusTwoPositiveDivisorPairs
open BlowupTwoDoubleLine (terminals terminals_eq)
open SurfaceGenusTwoPositiveSquare

private abbrev properKey (j : Fin 40) := key (Fin.natAdd 16 j)
private def lowIndex : Fin 15 → Fin 40 :=
  ![0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 27, 28, 29]
private def productIndex : Fin 6 → Fin 40 := ![31, 32, 33, 35, 36, 38]

private theorem low_values (r : Fin 15) :
    ancestorValueWith terminals (properKey (lowIndex r)) = 0 := by
  change SurfaceGenusTwo.ancestorValue low _ = _
  rw [ancestorValue_low low _ (by fin_cases r <;> rfl) (by fin_cases r <;> decide +kernel)]
  fin_cases r <;> decide +kernel

private def divA : Fin 6 → SurfaceBasisLabel X :=
  ![.hyperplane, .hyperplane, .hyperplane, .exceptional 0, .exceptional 0, .exceptional 1]
private def divB : Fin 6 → SurfaceBasisLabel X :=
  ![.hyperplane, .exceptional 0, .exceptional 1, .exceptional 0, .exceptional 1, .exceptional 1]

private theorem product_values (r : Fin 6) :
    ancestorValueWith terminals (properKey (productIndex r)) = 1/144 := by
  let b := BlowupTwoLineBP.line
  have he : X.effective.energy b = 1 := by decide +kernel
  have ha : (divA r).codimension = 1 := by fin_cases r <;> decide +kernel
  have hc : (divB r).codimension = 1 := by fin_cases r <;> decide +kernel
  have hk : properKey (productIndex r) = pairKey b ⟨divA r, 1⟩ ⟨divB r, 1⟩ := by
    fin_cases r <;> decide +kernel
  have hp : SurfaceGenusTwoBlowupRecursion.values 0 (b, .point) = 0 := by
    rw [← terminals_eq]
    decide +kernel
  have h := Option.some.inj ((queryValue?_firstDivisorPair 0 b he _ _ ha hc).symm.trans
    (queryValue?_primitiveDivisorProduct 0 b he _ _ ha hc))
  rw [hp, mul_zero, add_zero] at h
  rw [hk, ancestorValueWith_eq_of_table 0 1 terminals (fun s _ ↦ terminals_eq s) _ rfl
    (by exact he.le), h]
  fin_cases r <;> decide +kernel

private def squareIndex : Fin 19 → Fin 40 :=
  ![4, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 34, 37, 39]

private abbrev sq (j : Fin 19) := properKey (squareIndex j)

private theorem proper_has_square (j : Fin 19) : (squareMarks (sq j)).Nonempty := by
  fin_cases j <;> decide +kernel

private abbrev components :=
  BlowupTwoDoubleLineIncidence.withPointSupport BlowupTwoDoubleLineComponents.Third.backend

/-- A signed source in the square chosen by the original ordered ancestor evaluator. -/
private def part (j : Fin 19) (g : Fin 11) : ℚ :=
  let q := sq j
  let h := proper_has_square j
  pulledSquarePart (components.vertex next) (q.orderedInsertions.length - 1) q.beta
    (squareLowerPowers q h) (q.orderedLabels ∘ squareFrame q h) g

private theorem properSquare_sum (j : Fin 19) :
    ancestorValueWith terminals (sq j) = ∑ g, part j g := by
  change SurfaceGenusTwo.ancestorValue low _ = _
  rw [ancestorValue_pulledSquare low _ (by fin_cases j <;> decide +kernel)
      (by fin_cases j <;> decide +kernel) (proper_has_square j),
    ← vertex_eq, pulledSquare_eq_parts, ← component_eq, ← components.vertex_eq]
  simp only [part, funext next_eq]

/-- The forty ordinary ancestors in the order of the proper terms of the calibration frame. -/
def properValues (i : Fin 40) : ℚ :=
  (#[0, 0, 0, 0, -1/960, 0, 0, 0, 0, -1/2880, 0, 0, 0, 0, -1/2880, 1/240, 1/240, 1/240,
      5/576, 1/240, 1/240, 1/240, 5/576, 1/240, 1/240, 1/240, 5/576, 0, 0, 0, 0, 1/144,
      1/144, 1/144, 17/960, 1/144, 1/144, 17/960, 1/144, 17/960] : Array ℚ)[i.val]'i.isLt

private def row : Fin 19 → Fin 6 :=
  ![0, 1, 1, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 4, 5, 5, 5]

/-- Distinct signed contraction rows, including the leading rational-tail correction. -/
private def signed : Fin 6 → Fin 11 → ℚ :=
  ![![-1/960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1/2880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1/2880, 155/101088, 35/50544, 23/224640, 0, 7/33696, 31/16848, 0, 0, 1/8320, 1/56160],
    ![0, 155/67392, 35/33696, 23/224640, -41/143208, 7/11232, 155/33696, 0, 101/11456640,
        1/4160, 1/18720],
    0,
    ![0, 155/33696, 35/16848, 23/44928, 0, 7/16848, 31/5616, 749/168480, 0, 1/8320, 1/56160]]

set_option maxRecDepth 65536
set_option Elab.async false

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_0 (g : Fin 11) : part 0 g = signed (row 0) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_1 (g : Fin 11) : part 1 g = signed (row 1) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_2 (g : Fin 11) : part 2 g = signed (row 2) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_3 (g : Fin 11) : part 3 g = signed (row 3) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_4 (g : Fin 11) : part 4 g = signed (row 4) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_5 (g : Fin 11) : part 5 g = signed (row 5) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_6 (g : Fin 11) : part 6 g = signed (row 6) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_7 (g : Fin 11) : part 7 g = signed (row 7) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_8 (g : Fin 11) : part 8 g = signed (row 8) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_9 (g : Fin 11) : part 9 g = signed (row 9) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_10 (g : Fin 11) : part 10 g = signed (row 10) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_11 (g : Fin 11) : part 11 g = signed (row 11) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_12 (g : Fin 11) : part 12 g = signed (row 12) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_13 (g : Fin 11) : part 13 g = signed (row 13) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_14 (g : Fin 11) : part 14 g = signed (row 14) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_15 (g : Fin 11) : part 15 g = signed (row 15) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_16 (g : Fin 11) : part 16 g = signed (row 16) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_17 (g : Fin 11) : part 17 g = signed (row 17) g := by
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Evaluate every signed square term with its original curve splittings and marked tails.
private theorem signed_18 (g : Fin 11) : part 18 g = signed (row 18) g := by
  fin_cases g <;> decide +kernel

private theorem signed_sources (j : Fin 19) (g : Fin 11) : part j g = signed (row j) g := by
  fin_cases j
  · exact signed_0 g
  · exact signed_1 g
  · exact signed_2 g
  · exact signed_3 g
  · exact signed_4 g
  · exact signed_5 g
  · exact signed_6 g
  · exact signed_7 g
  · exact signed_8 g
  · exact signed_9 g
  · exact signed_10 g
  · exact signed_11 g
  · exact signed_12 g
  · exact signed_13 g
  · exact signed_14 g
  · exact signed_15 g
  · exact signed_16 g
  · exact signed_17 g
  · exact signed_18 g

private theorem square_total (j : Fin 19) :
    ancestorValueWith terminals (sq j) = properValues (squareIndex j) := by
  rw [properSquare_sum]
  refine (Finset.sum_congr rfl (fun g _ ↦ signed_sources j g)).trans ?_
  exact (by decide +kernel : ∀ r, ∑ g, signed (row r) g = properValues (squareIndex r)) j

/-- Original calibration ancestors at all fifteen constant and twenty-five strict-line keys. -/
theorem proper_accepted (j : Fin 40) :
    ancestorValueWith terminals (key (Fin.natAdd 16 j)) = properValues j := by
  have cases : ∀ k, (∃ i, lowIndex i = k) ∨ (∃ i, productIndex i = k) ∨
      ∃ i, squareIndex i = k := by decide +kernel
  rcases cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (low_values i).trans ((by decide +kernel : ∀ r, properValues (lowIndex r) = 0) i).symm
  · exact (product_values i).trans
      ((by decide +kernel : ∀ r, properValues (productIndex r) = 1/144) i).symm
  · exact square_total i

end AxiomaticGW.BlowupTwoDoubleLineInterior

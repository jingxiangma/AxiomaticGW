/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.NewSquareSources
public import AxiomaticGW.Surfaces.Fixtures.MixedExceptionalInteriorPairs.Squares

/-! # The fifteen additional ruling calibration squares

There are five constant-class terms. Five primitive exceptional squares with a disjoint
exceptional insertion occur in the mixed-exceptional frame. The other five contain a
hyperplane and vanish by incidence at each sewing.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior.NewSquares
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (terminals)
open BlowupTwoMixedExceptionalInteriorPairs.FaceSquares (vertexZero vertexZero_sound)

/-- Values of the five constant profiles followed by the ten primitive exceptional zeros. -/
def values (j : Fin 15) : ℚ :=
  Fin.addCases (m := 5) (n := 10) (motive := fun _ ↦ ℚ)
    ![-1/960, -1/2880, -1/2880, 49/5760, 49/1920] (fun _ ↦ 0) j

private def constantPart (j : Fin 5) (g : Fin 11) : ℚ :=
  if j.val < 3 then (if g = 0 then values (j.castAdd 10) else 0)
  else (if j = 3 then (1 : ℚ) else 3) *
    (![0, 1085/202176, 245/101088, 161/224640, 0, 0, 0, 0, 0, 0, 0] : Fin 11 → ℚ) g

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
-- Each original constant-class square retains all boundary and extra-marking corrections.
private theorem constant_parts (j : Fin 5) (g : Fin 11) :
    part 0 (j.castAdd 10) g = constantPart j g := by
  fin_cases j <;> fin_cases g <;> decide +kernel

private def hyperplaneIndex : Fin 5 → Fin 10 := ![0, 1, 2, 3, 8]
private def foreignIndex : Fin 5 → Fin 10 := ![4, 5, 6, 7, 9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
-- Check the effective splittings and opposite node labels of the 110 signed hyperplane sources.
private theorem hyperplane_parts (i : Fin 2) (s : Fin 5) (g : Fin 11) :
    part i (Fin.natAdd 5 (hyperplaneIndex s)) g = 0 := by
  let j := Fin.natAdd 5 (hyperplaneIndex s)
  apply pulledSquarePart_eq_zero_of_support _ _
    (vertexZero_sound (BlowupTwoRuling.Third.backend i) (ancestorValue low))
    1 (tailCurve i (slot j)) (powers i j) (labels i j) g
  fin_cases i <;> fin_cases s <;> fin_cases g <;> decide +kernel

private def mixedIndex (i : Fin 2) : Fin 5 → Fin 28 :=
  if i = 0 then ![6, 7, 8, 9, 11] else ![0, 2, 1, 3, 5]

private theorem foreign_zero (i : Fin 2) (s : Fin 5) :
    ancestorValueWith terminals (properKey i (slot (Fin.natAdd 5 (foreignIndex s)))) = 0 := by
  let q := BlowupTwoMixedExceptionalInteriorPairs.squareKey (mixedIndex i s)
  have h : properKey i (slot (Fin.natAdd 5 (foreignIndex s))) = q := by
    fin_cases i <;> fin_cases s <;> decide +kernel
  have he : BlowupTwoRuling.X.effective.energy q.beta ≤ 1 := by
    fin_cases i <;> fin_cases s <;> decide +kernel
  rw [h, ancestorValueWith_eq_of_table 0 1 terminals
    (fun s _ ↦ BlowupTwoDoubleLine.terminals_eq s) _ rfl he,
    ← ancestorValueWith_eq_of_table 0 1 BlowupTwoMixedExceptionalInteriorPairs.boundary
      (fun s _ ↦ BlowupTwoExceptionalPlaneZeroTable.table_eq s) _ rfl he]
  exact BlowupTwoMixedExceptionalInteriorPairs.square_values (mixedIndex i s)

private def absoluteConstant (i : Fin 2) (j : Fin 5) : Fin 5 :=
  if i = 0 then j else (![0, 2, 1, 3, 4] : Fin 5 → Fin 5) j

/-- Original reconstructed proper-square ancestors at their actual classes and absolute labels. -/
theorem accepted (i : Fin 2) (j : Fin 15) :
    ancestorValueWith terminals (properKey i (slot j)) = values j := by
  refine Fin.addCases (m := 5) (n := 10) (motive := fun r ↦
    ancestorValueWith terminals (properKey i (slot r)) = values r) ?_ ?_ j
  · intro k
    have hk : properKey i (slot (k.castAdd 10)) =
        properKey 0 (slot ((absoluteConstant i k).castAdd 10)) := by
      fin_cases i <;> fin_cases k <;> decide +kernel
    rw [hk, sum_parts]
    simp_rw [constant_parts]
    fin_cases i <;> fin_cases k <;> decide +kernel
  · intro k
    have cover : ∀ r, (∃ s, hyperplaneIndex s = r) ∨ ∃ s, foreignIndex s = r := by decide +kernel
    rcases cover k with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [sum_parts]
      simp only [hyperplane_parts, Finset.sum_const_zero, values, Fin.addCases_right]
    · simpa only [values, Fin.addCases_right] using foreign_zero i s

end AxiomaticGW.BlowupTwoRulingInterior.NewSquares

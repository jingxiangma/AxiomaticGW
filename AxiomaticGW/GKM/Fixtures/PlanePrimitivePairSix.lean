/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitivePairHigh
public import AxiomaticGW.GKM.Fixtures.PlaneGenusTwoFewMarkingsReplay

/-! # Plane lines with two units and six cotangent powers in genus two

All seven ordered splits occur in the plane benchmark. The bounded equivariant
wall calculation recovers the same values as the independent ordinary reconstruction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PlanePrimitivePairSix
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open GenusTwoPrimitivePair PrimitiveCalibrationPowers PrimitiveCalibrationEdges
open PlaneGenusTwoFewMarkingsReplay (requests values)

/-- Location of the ordered split in the original forty-eight-request benchmark. -/
def row (r : Fin 7) : Fin 48 := ⟨r.val + 3, by omega⟩

/-- These rows represent the line and both original unit insertions. -/
theorem frame (r : Fin 7) : requests (row r) =
    ⟨2, ![1], [⟨.unit, r.val⟩, ⟨.unit, 6-r.val⟩]⟩ := by
  revert r
  decide +kernel

local macro "plane_wall" : tactic => `(tactic|
  (have h : ∀ t, Active .plane 0 t := by decide +kernel
   norm_num [highValue, markedTail, tailColumns, Nat.Ico_zero_eq_range, Finset.sum_range_succ,
     localization, Fin.sum_univ_three, h, placements, eulerWeight,
     GenusTwoPairHodgeMoments.coefficient, PrimitiveCalibrationEdges.tangent, fan, wall,
     CurveConventionCertificate.character, CurveReplay.Plane.tables, presentation,
     PlaneQuantumPairs.presentation, PlaneQuantumPairs.weights, PlaneQuantumPairs.pairs,
     request, SurfaceFrames.Plane.request, Matrix.col_apply, Matrix.cons_val_two]
   all_goals field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]
   all_goals ring))

private theorem endpoint : highValue .plane 0 0 0 0 6 = 1/128 := by plane_wall
private theorem first : highValue .plane 0 0 0 1 5 = 3/128 := by plane_wall
private theorem second : highValue .plane 0 0 0 2 4 = 19/640 := by plane_wall
private theorem middle : highValue .plane 0 0 0 3 3 = 7/320 := by plane_wall

/-- The complete two-character answer is constant at every ordered split. -/
theorem exact_value (r : Fin 7) :
    highValue .plane 0 0 0 r.val (6-r.val) = (values (row r) : Coefficient) := by
  fin_cases r <;> norm_num [row, values]
  · exact endpoint
  · exact first
  · exact second
  · exact middle
  · exact (highValue_swap .plane 0 0 0 4 2).trans second
  · exact (highValue_swap .plane 0 0 0 5 1).trans first
  · exact (highValue_swap .plane 0 0 0 6 0).trans endpoint

/-- The original ordinary evaluator and the complete equivariant function agree
on the same labelled request. -/
theorem comparison (r : Fin 7) :
    BelorousskiPandharipande.planeQueryValue? (requests (row r)) = some (values (row r)) ∧
      highValue .plane 0 0 0 r.val (6-r.val) = (values (row r) : Coefficient) :=
  ⟨PlaneGenusTwoFewMarkingsReplay.accepted _, exact_value r⟩

end AxiomaticGW.GKM.PlanePrimitivePairSix

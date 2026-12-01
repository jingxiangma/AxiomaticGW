/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointDivisor

/-! # Clearing the spectral denominators in the six primary four-point tensors

Each primitive curve has at most three contributing fixed-point pairs. Their common
denominator is invertible over the character field. The resulting three polynomial
weights make exact comparison with entire four-point localization tables inexpensive.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open EquivariantCoefficients EquivariantCalibrationReplay
open SemisimpleCalibration FirstOrderFixedPoints
open BlowupQuantumIdempotents (Direction Index)
noncomputable section

def denominator : (X : SurfaceTarget) → Direction X → Coefficient
  | .plane, _ => x^4*y^4*(x-y)^4
  | .hirzebruchOne, d => ![(x-y)^4, x^4*y^4*(x-y)] d
  | .blowupTwo, d => ![(x-y)^4, y^4, x^4] d

def scaledWeight : (X : SurfaceTarget) → Direction X → Fin 3 → Coefficient
  | .plane, _ => ![x^3*(x-y)^3, -(y^3*(x-y)^3), x^3*y^3]
  | .hirzebruchOne, d => !![1,0,0;0,x^4,-y^4] d
  | .blowupTwo, d => Pi.single d 1

theorem denominator_ne (X : SurfaceTarget) (d : Direction X) : denominator X d ≠ 0 := by
  cases X <;> fin_cases d <;> simp +decide [denominator, x_ne_zero, y_ne_zero, x_sub_y_ne_zero]

/-- The cleared weights agree with the unspecialized native resolvent over the full field. -/
theorem scaledWeight_eq (X : SurfaceTarget) (d : Direction X) (t : Fin 3) :
    denominator X d * ((presentation X).weights d t /
      gap X d ((presentation X).pairs t).right ((presentation X).pairs t).left) =
      scaledWeight X d t := by
  have hne : ((presentation X).pairs t).right ≠ ((presentation X).pairs t).left := by
    cases X <;> fin_cases t <;> decide +kernel
  rw [← mul_div_assoc]
  apply (div_eq_iff (gap_ne_zero X d _ _ hne)).mpr
  cases X <;> fin_cases d <;> fin_cases t <;>
    simp +decide [denominator, scaledWeight, presentation, gap, energy, request,
      PlaneQuantumPairs.presentation, PlaneQuantumPairs.weights, PlaneQuantumPairs.pairs,
      BlowupQuantumIdempotents.OneBlowup.presentation, BlowupQuantumIdempotents.OneBlowup.weights,
      BlowupQuantumIdempotents.OneBlowup.pairs, BlowupQuantumIdempotents.TwoBlowups.presentation,
      BlowupQuantumIdempotents.TwoBlowups.weights, BlowupQuantumIdempotents.TwoBlowups.pairs,
      SurfaceFrames.Plane.request, SurfaceFrames.OneBlowup.request,
      SurfaceFrames.TwoBlowups.request,
      EquivariantCalibrationData.Plane.energy, EquivariantCalibrationData.OneBlowup.energy,
      EquivariantCalibrationData.TwoBlowups.energy, Matrix.cons_val_two, Matrix.cons_val_three,
      Pi.single_apply] <;>
    field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero] <;> ring

/-- Multiply the four-point degree by a known nonzero denominator before comparing it
with a submitted polynomial. The full primitive curve and all four states remain bound. -/
theorem basis_cross (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
    (state : Fin 4 → Index X) (f : Coefficient) :
    degree X d u (fun n ↦ (request X).restrictions.col (state n)) = f ↔
      (∑ t, scaledWeight X d t *
          ∏ n, ((presentation X).pairs t).diff ((request X).restrictions.col (state n))) =
        denominator X d * f := by
  rw [← mul_right_inj' (denominator_ne X d), degree_edges, Finset.mul_sum]
  simp only [← mul_assoc, scaledWeight_eq]

end
end AxiomaticGW.GKM.PrimitiveFourPoint

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEdgeBivector
public import AxiomaticGWTest.GKM.PrimitiveTaylorTranslation

/-! # Signed plane coefficients of the primitive Givental edge -/

@[expose] public section
namespace AxiomaticGWTest.GKM.PrimitiveEdgeBivector
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open AxiomaticGW.GKM.SemisimpleCalibration (presentation)
open AxiomaticGW.GKM.PrimitiveTaylorTranslation (withTranslation eq_iff)
open AxiomaticGW.GKM.PrimitiveEdgeBivector (flagCoefficient flagCoefficient_direction)
open BlowupQuantumIdempotents (Direction Index)

/-- For the first line degree of the plane, the ordered flags at fixed points 0 and 1
give opposite, nonzero coefficients for the two placements of a single cotangent power. -/
theorem plane_quadratic_flags (u : Direction .plane → Index .plane → Coefficient) :
    (flagCoefficient .plane 1 0 u 0 1).snd 0 = -(1 / y^3) ∧
    (flagCoefficient .plane 0 1 u 0 1).snd 0 = 1 / y^3 ∧ (1 / y^3 : Coefficient) ≠ 0 := by
  have hentry := (((eq_iff .plane 0 2 (u 0) _).mp rfl).1 0 1 (by decide)).trans
    PrimitiveTaylorTranslation.plane_quadratic.1
  have he : (presentation .plane).request.euler 1 = (x - y) * (-y) := rfl
  have h : (presentation .plane).request.euler 1 * withTranslation .plane 0 2 (u 0) 0 1 =
      -(1 / y^3) := by
    rw [hentry, he]
    field_simp [y_ne_zero, x_sub_y_ne_zero]
  simp only [flagCoefficient_direction, Nat.reduceAdd, pow_zero, pow_one, one_mul, neg_one_mul,
    h, neg_neg, true_and]
  exact one_div_ne_zero (pow_ne_zero 3 y_ne_zero)

end AxiomaticGWTest.GKM.PrimitiveEdgeBivector

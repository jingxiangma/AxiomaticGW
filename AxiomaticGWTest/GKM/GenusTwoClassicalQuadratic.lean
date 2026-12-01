/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadratic
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalTranslation

/-! # Nonzero and vanishing genus-two quadratic graph weights on the held surfaces -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalQuadratic
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open EquivariantCalibrationReplay (request)
open AdmcyclesHodgeStrataCandidates TensorProduct

/-- In the plane origin projector the pure κ₂ corolla cancels, a single
decorated loop flag has negative weight, and the double loop has order eight. -/
theorem plane_origin :
    let w := fun j ↦ weight ((request .plane).euler 0)
      (EllipticClassicalDiagonal.diagonal .plane 0) 1 (decorations (representative j))
    w 0 = 0 ∧ w 11 = -(x+y)^2/(288*x*y) ∧ w 16 = (x+y)^2/(1152*x*y) := by
  dsimp only
  have he : (request .plane).euler 0 ≠ 0 := mul_ne_zero x_ne_zero y_ne_zero
  simp only [weight_eq _ _ _ he]
  rw [show HodgeBoundarySquareRows.half 11 = -1/288 by decide +kernel,
    show HodgeBoundarySquareRows.half 16 = 1/1152 by decide +kernel,
    show HodgeBoundarySquareRows.half 0 = 0 by decide +kernel]
  norm_num [EllipticClassicalDiagonal.diagonal, request, SurfaceFrames.Plane.request]
  constructor <;> field_simp [x_ne_zero, y_ne_zero] <;> ring

/-- At the second toric fixed point the two exceptional divisors yield different
quadratic graph contributions before specializing either character. -/
theorem two_exceptionals {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V) :
    archive .blowupTwo 1 ev ((request .blowupTwo).restrictions.col 2) =
      (x ^ 2 / (x-y)) ⊗ₜ[ℚ] ev raw02Degree2 ∧
    archive .blowupTwo 1 ev ((request .blowupTwo).restrictions.col 3) = 0 ∧
    x ^ 2 / (x-y) ≠ 0 := by
  rw [← graph_eq_archive, ← graph_eq_archive, graph_tangent, graph_tangent]
  refine ⟨?_, ?_, div_ne_zero (pow_ne_zero _ x_ne_zero) x_sub_y_ne_zero⟩
  · congr 1
    change y * (x^2 / ((x-y)*y)) = _
    field_simp [x_sub_y_ne_zero, y_ne_zero]
  · change (0 * _) ⊗ₜ[ℚ] _ = _
    rw [zero_mul, TensorProduct.zero_tmul]

end AxiomaticGWTest.GKM.GenusTwoClassicalQuadratic

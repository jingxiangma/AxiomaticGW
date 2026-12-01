/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalDivisor

/-! # Signed genus-two classical graph contributions in the original surface frame -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalDivisor
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open EquivariantCalibrationReplay (request)
open AxiomaticGW.GKM.GenusTwoClassicalDivisor
open AdmcyclesHodgeStrataCandidates TensorProduct

/-- All five graph operations at the plane origin, before collecting the equal
separating classes. The inverse leg and translation have opposite signs. -/
theorem plane_origin :
    weight .plane (EllipticClassicalDiagonal.diagonal .plane)
      ((request .plane).restrictions.col 0) 0 =
        ![(x+y)/12, -(x+y)/12, -(x+y)/24, -(x+y)/24, -(x+y)/24] := by
  funext j
  rw [weight_eq]
  have scalar (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z :=
    ratCast_smul_eq ℚ Coefficient q z
  rw [scalar]
  fin_cases j <;>
    norm_num [raw01Degree1Coordinates, EllipticClassicalDiagonal.diagonal, request,
      SurfaceFrames.Plane.request, Matrix.col_apply,
      x_ne_zero, y_ne_zero] <;> field_simp [x_ne_zero, y_ne_zero] <;> ring

/-- The exceptional insertion E₁ sees two distinct fixed points of the twice-blown-up
plane. Their native ordered Hodge terms sum to the signed nonzero scalar −2xy. -/
theorem exceptional_first {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V) :
    (∑ i, archive .blowupTwo ev ((request .blowupTwo).restrictions.col 2) i) =
      (-2*x*y) ⊗ₜ[ℚ] ev raw01Degree1 ∧ (-2*x*y : Coefficient) ≠ 0 := by
  constructor
  · simp only [← graph_eq_archive, graph_diagonal, ← TensorProduct.sum_tmul]
    congr 1
    norm_num [request, SurfaceFrames.TwoBlowups.request, Fin.sum_univ_succ, Matrix.col_apply,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  · exact mul_ne_zero (mul_ne_zero (by norm_num) x_ne_zero) y_ne_zero

end AxiomaticGWTest.GKM.GenusTwoClassicalDivisor

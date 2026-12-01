/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubic

/-! # Cubic Hodge signs and separating normalization in the original graph frame -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalCubic
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open GenusTwoClassicalCubic GenusTwoClassicalCubicRows
open GenusTwoClassicalDivisor (coefficients)
open TensorProduct
open EquivariantCalibrationReplay (request)

-- The cubic κ₃ coefficient only receives the genuine logarithm. For a
-- nonseparating node the mixed flag has opposite sign and retains order two.
example : cubic 0 = 1 ∧ triple 0 = 0 ∧ cubic 26 = 1 ∧ cubic 27 = -(1/2) ∧
    (profiles 27).symmetry = 2 ∧ (profiles 47).symmetry = 4 ∧ boundary 47 = 1 := by
  decide +kernel

private theorem tangent_sum (X : SurfaceTarget) (i : BlowupQuantumIdempotents.Index X) :
    (EllipticClassicalDiagonal.tangent X i 0)⁻¹ + (EllipticClassicalDiagonal.tangent X i 1)⁻¹ =
      (request X).tangentSum i / (request X).euler i := by
  rw [(EllipticClassicalDiagonal.tangent_frame X i).1,
    (EllipticClassicalDiagonal.tangent_frame X i).2]
  exact inv_add_inv (EllipticClassicalDiagonal.tangent_ne_zero X i 0)
    (EllipticClassicalDiagonal.tangent_ne_zero X i 1)

/-- The sum of both native ordered terms at the origin of the plane. -/
example : coefficients .plane 0 1 2 + coefficients .plane 0 2 1 = -(x⁻¹+y⁻¹) := by
  rw [coefficients_cubic, tangent_sum]
  change -((x+y)/(x*y)) = _
  rw [inv_add_inv x_ne_zero y_ne_zero]

/-- The two exceptional columns have different cubic graph values at the second
toric fixed point of the twice-blown-up plane, with both characters retained. -/
theorem exceptional_columns {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)
    (hw : ∀ j, cubicWitness.weights j ≠ 0 →
      ev (RelationCertificate.interpret columns (rows j)) = 0) :
    graph .blowupTwo 1 ev ((request .blowupTwo).restrictions.col 2) =
      (-(x / (x-y))) ⊗ₜ[ℚ] ev AdmcyclesHodgeStrataCandidates.raw12Degree3 ∧
    graph .blowupTwo 1 ev ((request .blowupTwo).restrictions.col 3) = 0 ∧
      -(x / (x-y)) ≠ 0 := by
  rw [graph_tangent _ _ _ _ hw, graph_tangent _ _ _ _ hw]
  refine ⟨?_, ?_, neg_ne_zero.mpr (div_ne_zero x_ne_zero x_sub_y_ne_zero)⟩
  · congr 1
    rw [tangent_sum]
    change -(y * (x / ((x-y)*y))) = _
    field_simp [x_sub_y_ne_zero, y_ne_zero]
  · change (-(0 * _)) ⊗ₜ[ℚ] _ = _
    rw [zero_mul, neg_zero, TensorProduct.zero_tmul]

end AxiomaticGWTest.GKM.GenusTwoClassicalCubic

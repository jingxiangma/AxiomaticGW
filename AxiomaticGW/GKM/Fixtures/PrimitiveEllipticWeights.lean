/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration

/-! # Elliptic graph weights over the full first-order Novikov ring

The classical Bernoulli diagonal and the primitive native coefficient share one
linear loop matrix. The moving marking, the flat unit, the lifted projector norm,
and its two-flag inverse are multiplied before extracting a curve coefficient.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveElliptic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

variable (X : SurfaceTarget) (c : Direction X → Index X → Coefficient)

/-- Classical and primitive terms of the linear loop, in the moving projector basis. -/
def linearMatrix : Matrix (Index X) (Index X) (Scalars Coefficient (Direction X)) :=
  diagonal (fun i ↦ TrivSqZeroExt.inl (EllipticClassicalDiagonal.diagonal X i)) +
    PrimitiveLoopTranslation.coefficient X (fun d ↦ linear X d (c d) *ᵥ 1)

theorem linear_constant (i j : Index X) :
    (linearMatrix X c i j).fst = diagonal (EllipticClassicalDiagonal.diagonal X) i j := by
  by_cases h : i = j
  · subst j
    simp only [linearMatrix, Matrix.add_apply, diagonal_apply_eq, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, PrimitiveLoopTranslation.coefficient, TrivSqZeroExt.fst_inr, add_zero]
  · simp only [linearMatrix, Matrix.add_apply, diagonal_apply_ne _ h, zero_add,
      PrimitiveLoopTranslation.coefficient, TrivSqZeroExt.fst_inr]

theorem linear_coefficient (d : Direction X) (i j : Index X) :
    (linearMatrix X c i j).snd d = linear X d (c d) i j := by
  have h := (linear_translation X d (c d)).symm
  by_cases hij : i = j
  · subst j
    simp only [linearMatrix, Matrix.add_apply, diagonal_apply_eq, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, zero_add, PrimitiveLoopTranslation.coefficient,
      TrivSqZeroExt.snd_inr, h]
  · simp only [linearMatrix, Matrix.add_apply, diagonal_apply_ne _ hij, zero_add,
      PrimitiveLoopTranslation.coefficient, TrivSqZeroExt.snd_inr, h]

/-- The true linear symplectic condition includes the moving diagonal metric. -/
theorem linear_selfAdjoint :
    (presentation X).gram * linearMatrix X c =
      (linearMatrix X c).transpose * (presentation X).gram := by
  simp only [linearMatrix, mul_add, transpose_add, add_mul, diagonal_transpose,
    ← PrimitiveLoopTranslation.gram_selfAdjoint]
  congr 1
  have hg : (presentation X).gram =
      diagonal (norm (presentation X).request.euler (presentation X).pairs
        (presentation X).weights) := by
    funext i j
    exact (presentation X).projector_metric i j
  rw [hg, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- The primitive component of the quadratic unit translation is the row sum of
the determined positive-degree linear coefficient. -/
theorem unit_translation (d : Direction X) :
    coeff (linearMatrix X c *ᵥ 1) d = linear X d (c d) *ᵥ 1 := by
  funext i
  simp only [coeff, mulVec, dotProduct, Pi.one_apply, mul_one, TrivSqZeroExt.snd_sum,
    Finset.sum_apply, linear_coefficient]

/-- A nonseparating node uses the diagonal of the actual two-flag tensor
B G⁻¹, the genus-zero three-point vertex norm, and the full moving marking. -/
theorem contracted_node (a : Index X → Coefficient) (d : Direction X) :
    let s := presentation X
    let v := spectrum (request X).euler s.pairs s.weights (flat a)
    (∑ i, norm s.request.euler s.pairs s.weights i * v i *
        (linearMatrix X c * s.inverseGram) i i).snd d =
      (GenusOnePsi.loopExpression.graph.automorphismCount : Coefficient) *
        loopWeight X d (c d) a := by
  dsimp only
  let s := presentation X
  let v := spectrum (request X).euler s.pairs s.weights (flat a)
  have term (i : Index X) :
      norm s.request.euler s.pairs s.weights i * v i *
        (linearMatrix X c * s.inverseGram) i i = v i * linearMatrix X c i i := by
    rw [BlowupQuantumIdempotents.Presentation.inverseGram, mul_diagonal]
    calc
      _ = (v i * linearMatrix X c i i) *
          (norm s.request.euler s.pairs s.weights i *
            inverseNorm s.request.euler s.pairs s.weights i) := by ring
      _ = _ := by rw [norm_mul_inverseNorm _ _ _ s.euler_ne, mul_one]
  change (∑ i, norm s.request.euler s.pairs s.weights i * v i *
    (linearMatrix X c * s.inverseGram) i i).snd d = _
  simp_rw [term]
  have hv (i : Index X) : (v i).snd d = moving X d a i :=
    congrFun (spectrum_coefficient X d a) i
  have h0 (i : Index X) : (v i).fst = a i := rfl
  rw [loopWeight, GenusOnePsi.loop_automorphisms]
  simp only [Nat.cast_ofNat, TrivSqZeroExt.snd_sum, Finset.sum_apply, TrivSqZeroExt.snd_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, h0, hv, linear_constant,
    diagonal_apply_eq, linear_coefficient, linear_diagonal, Finset.sum_add_distrib, classicalWeight]
  field_simp
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end AxiomaticGW.GKM.PrimitiveElliptic

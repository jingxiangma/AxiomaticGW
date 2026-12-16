/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticWeights
public import AxiomaticGW.GKM.Fixtures.PrimitiveTaylorTranslation

/-! # The quadratic loop in the lifted projector basis

After the constant projector change, the primitive transport multiplies the
classical Bernoulli series on the right. At order two this gives a mixed
term with the Bernoulli coefficient at the input column. The metric here is
the full moving metric, including its primitive Novikov coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveQuadraticLoop

open EquivariantCoefficients SemisimpleCalibration FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveElliptic (linear linearMatrix)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne

variable (X : SurfaceTarget)

/-- Endomorphisms in fixed-point coordinates over the first positive energy window. -/
abbrev Mat := Matrix (Index X) (Index X) (Scalars Coefficient (Direction X))

/-- The linear term of the diagonal Bernoulli series at zero curve. -/
def constantOne : Mat X :=
  Matrix.diagonal fun i ↦ TrivSqZeroExt.inl (bernoulliOne X i)

/-- The quadratic term of the same exponential, with the factorial denominator. -/
def constantTwo : Mat X :=
  Matrix.diagonal fun i ↦ TrivSqZeroExt.inl (bernoulliOne X i ^ 2 / 2)

/-- Linear loop with zero constant part and the normalized primitive coefficients. -/
def primitiveOne : Mat X :=
  PrimitiveLoopTranslation.coefficient X (fun d ↦ linear X d 0 *ᵥ 1)

/-- Primitive second Taylor coefficient before multiplying by the classical series. -/
def primitiveTwo : Mat X :=
  PrimitiveTaylorTranslation.coefficient X 2
    (fun d ↦ PrimitiveTaylorTranslation.offDiagonal X d 2 *ᵥ 1)

/-- The full coefficient at order two, including the mixed term. -/
def quadratic : Matrix (Index X) (Index X) (Scalars Coefficient (Direction X)) :=
  constantTwo X + primitiveOne X * constantOne X + primitiveTwo X

private theorem gram_diagonal : (presentation X).gram =
    Matrix.diagonal (norm (presentation X).request.euler (presentation X).pairs
      (presentation X).weights) := by
  funext i j
  exact (presentation X).projector_metric i j

private theorem constant_adjoint (u : Index X → Scalars Coefficient (Direction X)) :
    (Matrix.diagonal u).transpose * (presentation X).gram =
      (presentation X).gram * Matrix.diagonal u := by
  rw [gram_diagonal, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem constant_square : constantTwo X + constantTwo X =
    constantOne X * constantOne X := by
  rw [constantOne, constantTwo, diagonal_mul_diagonal, diagonal_add]
  congr 1
  funext i
  simp only [← TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_mul_inl]
  congr 1
  ring

private theorem primitive_skew :
    (primitiveTwo X).transpose * (presentation X).gram =
      -((presentation X).gram * primitiveTwo X) := by
  rw [primitiveTwo, PrimitiveTaylorTranslation.gram_signedAdjoint _ _ _ (fun _ ↦ Or.inr rfl),
    show ((-1 : Scalars Coefficient (Direction X)) ^ (2 + 1)) = -1 by ring, neg_one_smul]

/-- The order-two metric identity before projection to the bounded energy window. -/
theorem metric :
    (presentation X).gram * quadratic X + (quadratic X).transpose * (presentation X).gram =
      (linearMatrix X 0).transpose * (presentation X).gram * linearMatrix X 0 := by
  have hp : primitiveOne X * primitiveOne X = 0 := by
    funext i j
    simp only [primitiveOne, Matrix.mul_apply, PrimitiveLoopTranslation.coefficient,
      TrivSqZeroExt.inr_mul_inr, Finset.sum_const_zero, Matrix.zero_apply]
  have ha : (primitiveOne X).transpose * (presentation X).gram =
      (presentation X).gram * primitiveOne X := (PrimitiveLoopTranslation.gram_selfAdjoint ..).symm
  have hb : (constantOne X).transpose * (presentation X).gram =
      (presentation X).gram * constantOne X := constant_adjoint X _
  have hc : (constantTwo X).transpose * (presentation X).gram =
      (presentation X).gram * constantTwo X := constant_adjoint X _
  rw [← PrimitiveElliptic.linear_selfAdjoint, show linearMatrix X 0 =
    constantOne X + primitiveOne X from rfl, Matrix.mul_assoc]
  rw [quadratic, transpose_add, transpose_add, transpose_mul, add_mul, add_mul, hc,
    primitive_skew, Matrix.mul_assoc _ _ (presentation X).gram, ha,
    ← Matrix.mul_assoc _ _ (primitiveOne X),
    hb, Matrix.mul_assoc]
  simp only [mul_add, add_mul, hp, add_zero, ← constant_square]
  abel


theorem quadratic_constant (i j : Index X) :
    (quadratic X i j).fst = Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 2 / 2) i j := by
  simp only [quadratic, constantTwo, primitiveOne, constantOne, primitiveTwo, Matrix.add_apply,
    mul_diagonal, PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, zero_mul, add_zero]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, diagonal_apply_eq, TrivSqZeroExt.fst_inl]
  · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, TrivSqZeroExt.fst_zero]

/-- Classical multiplication on the right uses the input column's Bernoulli coefficient. -/
theorem quadratic_coefficient (d : Direction X) (i j : Index X) :
    (quadratic X i j).snd d =
      linear X d 0 i j * bernoulliOne X j + PrimitiveTaylorTranslation.offDiagonal X d 2 i j := by
  have hz : (constantTwo X i j).snd = 0 := by
    by_cases hij : i = j
    · subst j
      rw [constantTwo, diagonal_apply_eq, TrivSqZeroExt.snd_inl]
    · rw [constantTwo, diagonal_apply_ne _ hij, TrivSqZeroExt.snd_zero]
  have he := (PrimitiveTaylorTranslation.even_completion X (by decide : Even 2) d _
    (Or.inr rfl)).2
  simp only [quadratic, primitiveOne, constantOne, primitiveTwo, Matrix.add_apply, mul_diagonal,
    PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient, he,
    ← PrimitiveElliptic.linear_translation, TrivSqZeroExt.snd_add, hz, zero_add,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, zero_smul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]

end AxiomaticGW.GKM.PrimitiveQuadraticLoop

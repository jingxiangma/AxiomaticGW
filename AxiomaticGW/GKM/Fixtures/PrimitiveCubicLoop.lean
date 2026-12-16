/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicHodge

/-! # Cubic symplecticity in the moving primitive projector basis

The primitive Taylor series multiplies the classical Bernoulli series on
the right. We choose the zero diagonal for the pure third coefficient.
The metric identity allows an odd diagonal gauge, so the choice and its
geometric interpretation require separate justification. All products take
place in the first-order curve ring with its full moving metric.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicLoop
open EquivariantCoefficients SemisimpleCalibration FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveElliptic (linear linearMatrix)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open PrimitiveQuadraticLoop
open GenusTwoClassicalCubic (cubicLog)
open PrimitiveTaylorTranslation (offDiagonal)

variable (X : SurfaceTarget)

/-- The third classical Bernoulli coefficient, including the odd logarithm. -/
def constantThree : Mat X :=
  Matrix.diagonal fun i ↦ TrivSqZeroExt.inl (bernoulliOne X i ^ 3 / 6 + cubicLog X i)

/-- Choose the pure third Taylor coefficient with zero diagonal. -/
def primitiveThree : Mat X :=
  PrimitiveTaylorTranslation.coefficient X 3 (fun d ↦ offDiagonal X d 3 *ᵥ 1)

/-- Third coefficient with the classical loop multiplying on the right. -/
def cubic : Mat X :=
  constantThree X + primitiveOne X * constantTwo X + primitiveTwo X * constantOne X +
    primitiveThree X

/-- Quadratic adjoint appearing on a branch of a mixed cubic edge. -/
def dualQuadratic : Mat X :=
  constantTwo X + constantOne X * primitiveOne X - primitiveTwo X

/-- The cubic adjoint with the Bernoulli coefficients on the output row.
Its negative is the cubic inverse leg. -/
def dualCubic : Mat X :=
  constantThree X + constantTwo X * primitiveOne X - constantOne X * primitiveTwo X +
    primitiveThree X

private theorem constant_adjoint (u : Index X → Scalars Coefficient (Direction X)) :
    (Matrix.diagonal u).transpose * (presentation X).gram =
      (presentation X).gram * Matrix.diagonal u := by
  have hg : (presentation X).gram = Matrix.diagonal (norm (presentation X).request.euler
      (presentation X).pairs (presentation X).weights) :=
    funext fun i ↦ funext fun j ↦ (presentation X).projector_metric i j
  rw [hg, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem first_adjoint :
    (primitiveOne X).transpose * (presentation X).gram =
      (presentation X).gram * primitiveOne X := (PrimitiveLoopTranslation.gram_selfAdjoint ..).symm

private theorem second_adjoint :
    (primitiveTwo X).transpose * (presentation X).gram =
      -((presentation X).gram * primitiveTwo X) := by
  rw [primitiveTwo, PrimitiveTaylorTranslation.gram_signedAdjoint _ _ _ (fun _ ↦ Or.inr rfl),
    show ((-1 : Scalars Coefficient (Direction X)) ^ (2 + 1)) = -1 by ring, neg_one_smul]

private theorem third_adjoint :
    (primitiveThree X).transpose * (presentation X).gram =
      (presentation X).gram * primitiveThree X := by
  rw [primitiveThree, PrimitiveTaylorTranslation.gram_signedAdjoint _ _ _ (fun _ ↦ Or.inr rfl),
    show ((-1 : Scalars Coefficient (Direction X)) ^ (3 + 1)) = 1 by ring, one_smul]

/-- The quadratic inverse coefficient is the unsigned moving adjoint. -/
theorem quadratic_adjoint :
    (quadratic X).transpose * (presentation X).gram = (presentation X).gram * dualQuadratic X := by
  simp only [quadratic, dualQuadratic, transpose_add, transpose_mul, add_mul, mul_add, mul_sub,
    constantOne, constantTwo, Matrix.mul_assoc, first_adjoint, second_adjoint, constant_adjoint]
  rw [← Matrix.mul_assoc _ _ (primitiveOne X), constant_adjoint, Matrix.mul_assoc, sub_eq_add_neg]

/-- The adjoint is taken for the full moving metric of the primitive frame. -/
theorem cubic_adjoint :
    (cubic X).transpose * (presentation X).gram = (presentation X).gram * dualCubic X := by
  simp only [cubic, dualCubic, transpose_add, transpose_mul, add_mul, mul_add, mul_sub,
    constantOne, constantTwo, constantThree, Matrix.mul_assoc, first_adjoint, second_adjoint,
    third_adjoint, constant_adjoint, mul_neg]
  rw [← Matrix.mul_assoc _ _ (primitiveOne X), constant_adjoint,
    ← Matrix.mul_assoc _ _ (primitiveTwo X), constant_adjoint, Matrix.mul_assoc,
    Matrix.mul_assoc, sub_eq_add_neg]

private theorem square_zero : primitiveOne X * primitiveOne X = 0 :=
  PrimitiveTaylorTranslation.coefficient_mul X 1 1
    (fun d ↦ linear X d 0 *ᵥ 1) (fun d ↦ linear X d 0 *ᵥ 1)

/-- Both mixed products keep the primitive correction linear in the curves. -/
theorem mixed :
    cubic X + dualQuadratic X * linearMatrix X 0 =
      linearMatrix X 0 * quadratic X + dualCubic X := by
  have hu : primitiveOne X * primitiveTwo X = 0 :=
    PrimitiveTaylorTranslation.coefficient_mul X 1 2
      (fun d ↦ linear X d 0 *ᵥ 1) (fun d ↦ offDiagonal X d 2 *ᵥ 1)
  have hv : primitiveTwo X * primitiveOne X = 0 :=
    PrimitiveTaylorTranslation.coefficient_mul X 2 1
      (fun d ↦ offDiagonal X d 2 *ᵥ 1) (fun d ↦ linear X d 0 *ᵥ 1)
  have hb : primitiveOne X * (primitiveOne X * constantOne X) = 0 := by
    rw [← Matrix.mul_assoc, square_zero, zero_mul]
  have hc : constantTwo X * constantOne X = constantOne X * constantTwo X := by
    rw [constantOne, constantTwo, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [show linearMatrix X 0 = constantOne X + primitiveOne X from rfl]
  simp only [dualQuadratic, dualCubic, quadratic, cubic, mul_add, add_mul, sub_mul,
    Matrix.mul_assoc, hu, hv, hb, hc, square_zero, mul_zero]
  abel

/-- The coefficient of degree three in the signed metric identity
`R(-z)ᵀ G R(z) = G` on the full moving projector frame. -/
theorem metric :
    (presentation X).gram * cubic X +
        (quadratic X).transpose * (presentation X).gram * linearMatrix X 0 =
      (linearMatrix X 0).transpose * (presentation X).gram * quadratic X +
        (cubic X).transpose * (presentation X).gram := by
  rw [quadratic_adjoint, cubic_adjoint, ← PrimitiveElliptic.linear_selfAdjoint,
    Matrix.mul_assoc, Matrix.mul_assoc, ← mul_add, ← mul_add, mixed]

/-- Classical part of the third coefficient. -/
theorem cubic_constant (i j : Index X) :
    (cubic X i j).fst =
      Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 3 / 6 + cubicLog X k) i j := by
  simp only [cubic, constantThree, constantTwo, constantOne, primitiveOne, primitiveTwo,
    primitiveThree, mul_diagonal, Matrix.add_apply, PrimitiveLoopTranslation.coefficient,
    PrimitiveTaylorTranslation.coefficient, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inr, zero_mul, add_zero]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, diagonal_apply_eq, TrivSqZeroExt.fst_inl]
  · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, TrivSqZeroExt.fst_zero]

private theorem constantThree_snd (i j : Index X) : (constantThree X i j).snd = 0 := by
  by_cases hij : i = j
  · subst j
    rw [constantThree, diagonal_apply_eq, TrivSqZeroExt.snd_inl]
  · rw [constantThree, diagonal_apply_ne _ hij, TrivSqZeroExt.snd_zero]

private theorem pure (d : Direction X) (m : ℕ) :
    PrimitiveTaylorTranslation.withTranslation X d m (offDiagonal X d m *ᵥ 1) =
      offDiagonal X d m := by
  rw [PrimitiveTaylorTranslation.withTranslation, sub_self, diagonal_zero', add_zero]

/-- The order-two and order-one primitive pieces see the input column of
the classical factor, since that factor is on the right. -/
theorem cubic_coefficient (d : Direction X) (i j : Index X) :
    (cubic X i j).snd d = offDiagonal X d 3 i j + offDiagonal X d 2 i j * bernoulliOne X j +
      linear X d 0 i j * (bernoulliOne X j ^ 2 / 2) := by
  simp only [cubic, constantOne, constantTwo, primitiveOne, primitiveTwo, primitiveThree,
    Matrix.add_apply, mul_diagonal, PrimitiveLoopTranslation.coefficient,
    PrimitiveTaylorTranslation.coefficient, pure, ← PrimitiveElliptic.linear_translation,
    TrivSqZeroExt.snd_add, constantThree_snd, zero_add, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, zero_smul,
    op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fourth coefficient of the translation determined by `RT = z(R1 - 1)`. -/
def translation : Index X → Scalars Coefficient (Direction X) :=
  (cubic X - quadratic X * linearMatrix X 0 -
    linearMatrix X 0 * (quadratic X - linearMatrix X 0 * linearMatrix X 0)) *ᵥ 1

/-- Summing the cubic adjoint over the input projectors gives the unit translation. -/
theorem translation_eq : translation X = dualCubic X *ᵥ 1 := by
  have hs : constantOne X * constantOne X = constantTwo X + constantTwo X := by
    rw [constantOne, constantTwo, diagonal_mul_diagonal, diagonal_add]
    congr 1
    funext i
    simp only [← TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_mul_inl]
    congr 1
    ring
  have hq : dualQuadratic X = linearMatrix X 0 * linearMatrix X 0 - quadratic X := by
    rw [show linearMatrix X 0 = constantOne X + primitiveOne X from rfl]
    simp only [dualQuadratic, quadratic, add_mul, mul_add, square_zero, hs]
    abel
  have hm := mixed X
  rw [hq, sub_mul, Matrix.mul_assoc] at hm
  unfold translation
  congr 1
  apply add_left_cancel (a := linearMatrix X 0 * quadratic X)
  rw [← hm, mul_sub]
  abel

/-- At curve zero the adjoint has the same classical diagonal as the positive loop. -/
theorem dualCubic_constant (i j : Index X) :
    (dualCubic X i j).fst =
      Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 3 / 6 + cubicLog X k) i j := by
  simp only [dualCubic, constantOne, constantTwo, constantThree, primitiveOne, primitiveTwo,
    primitiveThree, Matrix.add_apply, Matrix.sub_apply, diagonal_mul,
    PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inr, mul_zero, add_zero, sub_zero, diagonal_apply,
    apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero]

/-- The cubic adjoint acts on each input before the inverse classical loop.
Both Bernoulli coefficients use the output index. -/
theorem dualCubic_coefficient (d : Direction X) (i j : Index X) :
    (dualCubic X i j).snd d =
      offDiagonal X d 3 i j - bernoulliOne X i * offDiagonal X d 2 i j +
        bernoulliOne X i ^ 2 / 2 * linear X d 0 i j := by
  simp only [dualCubic, Matrix.add_apply, Matrix.sub_apply, constantOne, constantTwo,
    diagonal_mul, primitiveOne, primitiveTwo, primitiveThree, PrimitiveLoopTranslation.coefficient,
    PrimitiveTaylorTranslation.coefficient, pure, ← PrimitiveElliptic.linear_translation,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, constantThree_snd, zero_add,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    smul_zero, add_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  abel

/-- At the zero curve the quartic unit coefficient is the cubic Bernoulli entry. -/
theorem translation_constant (i : Index X) :
    (translation X i).fst = bernoulliOne X i ^ 3 / 6 + cubicLog X i := by
  rw [translation_eq]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, TrivSqZeroExt.fst_sum,
    dualCubic_constant, diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- On a primitive curve the unit instead sees the Bernoulli coefficients
of the output row, from the inverse classical loop on the left. -/
theorem translation_coefficient (d : Direction X) (i : Index X) :
    (translation X i).snd d =
      ∑ j, (offDiagonal X d 3 i j - bernoulliOne X i * offDiagonal X d 2 i j +
        bernoulliOne X i ^ 2 / 2 * linear X d 0 i j) := by
  rw [translation_eq]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, TrivSqZeroExt.snd_sum,
    Finset.sum_apply, dualCubic_coefficient]

end AxiomaticGW.GKM.PrimitiveCubicLoop

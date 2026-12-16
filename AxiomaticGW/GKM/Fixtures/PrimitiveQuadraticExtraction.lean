/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticAlgebra
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionData
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass

/-! # Primitive coefficient of the two-marked elliptic contraction

The signed inverse coefficient is formed in the Novikov quotient. On every
off-diagonal pair the classical coefficient vanishes, so only the original
restriction columns can contribute to the first positive energy.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)
open EllipticPairQuadraticTrace

variable (X : SurfaceTarget) (d : Fin (count X)) (j l : Index X)

private theorem projected_extract (f : NovikovSeries X.effective Coefficient) :
    equiv X Coefficient (project X.effective (bound X) f) = extract X Coefficient f := rfl

private theorem projected_offDiagonal (i j k m : Index X) (h : i ≠ j) (g : k ≠ m) :
    projectedLoop X i j * projectedLoop X k m = 0 := by
  apply (equiv X Coefficient).injective
  rw [map_mul, map_zero]
  apply TrivSqZeroExt.ext <;>
    simp only [projectedLoop, Matrix.map_apply, projected_extract, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, loop_zero, diagonal_apply_ne _ h, diagonal_apply_ne _ g,
      zero_mul, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, op_smul_eq_smul,
      zero_smul, add_zero]

private theorem projected_diagonal (i : Index X) :
    2 * (Matrix.map (quadraticSeries X) (project X.effective (bound X))) i i =
      projectedLoop X i i ^ 2 := by
  apply (equiv X Coefficient).injective
  rw [projectedLoop, Matrix.map_apply, Matrix.map_apply, two_mul, pow_two, map_add, map_mul,
    projected_extract, projected_extract]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, loop_zero, diagonal_apply_eq]
    change quadraticSeries X i i 0 + quadraticSeries X i i 0 = _
    rw [quadratic_zero, diagonal_apply_eq]
    ring
  · funext k
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.add_apply,
      op_smul_eq_smul, Pi.smul_apply, extract_loop, PrimitiveElliptic.linear_diagonal]
    change quadraticSeries X i i (curve X k) + quadraticSeries X i i (curve X k) = _
    simp only [quadratic_curve, PrimitiveElliptic.linear_diagonal, Pi.zero_apply,
      zero_mul, PrimitiveTaylorTranslation.offDiagonal, ↓reduceIte, smul_zero, add_zero]

private theorem projected_entry (i k : Index X) (h : i ≠ k) :
    (equiv X Coefficient (project X.effective (bound X) (quadraticSeries X i k) +
      (12 * projectedLoop X i i - projectedLoop X k k) * projectedLoop X i k)).fst = 0 ∧
    (equiv X Coefficient (project X.effective (bound X) (quadraticSeries X i k) +
      (12 * projectedLoop X i i - projectedLoop X k k) * projectedLoop X i k)).snd d =
      PrimitiveTaylorTranslation.offDiagonal X (direction X d) 2 i k +
      12 * EllipticClassicalDiagonal.diagonal X i *
        PrimitiveLoopTranslation.offDiagonal X (direction X d) i k := by
  have hz : (extract X Coefficient (quadraticSeries X i k)).fst = 0 :=
    (quadratic_zero X i k).trans (diagonal_apply_ne _ h)
  have hc : (extract X Coefficient (quadraticSeries X i k)).snd d = _ := quadratic_curve X d i k
  simp only [projectedLoop, Matrix.map_apply, map_add, map_sub, map_mul, map_ofNat,
    projected_extract, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, loop_zero, extract_loop, hz, hc,
    diagonal_apply_ne _ h, diagonal_apply_eq, mul_zero, zero_mul, add_zero,
    PrimitiveElliptic.linear, Matrix.add_apply, true_and]
  rw [show TrivSqZeroExt.fst
      (12 : FirstOrderFixedPoints.Scalars Coefficient (Fin (count X))) = 12 from rfl]
  ring

/-- Extract the primitive curve only after contracting both transported columns. -/
theorem contraction_curve :
    (equiv X Coefficient (contraction (projectedLoop X) (projectedCorrection X)
      (fun i ↦ project X.effective (bound X) (forwardSeries X i j))
      (fun i ↦ project X.effective (bound X) (forwardSeries X i l)))).snd d / 24 =
    value X (direction X d) ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  rw [projectedCorrection, reduce_contraction _ _ _ (projected_offDiagonal X) _
    (projected_diagonal X), value]
  simp only [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_apply, Matrix.map_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : i = k
  · subst k
    simp only [sub_self, mul_zero, map_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]
  obtain ⟨hz, hc⟩ := projected_entry X d i k h
  rw [map_mul, TrivSqZeroExt.snd_mul, hz, zero_smul, zero_add, op_smul_eq_smul,
    Pi.smul_apply, smul_eq_mul, hc, mul_comm]
  simp only [map_mul, map_sub, projected_extract, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_sub, state_zero, col_apply]

end AxiomaticGW.GKM.PrimitiveNovikovWindow

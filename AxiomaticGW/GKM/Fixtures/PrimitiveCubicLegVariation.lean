/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedLeg
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
import AxiomaticGW.GKM.GiventalThreePoint

/-! # Primitive variation of the marked leg through the cubic jet

A marked flat state varies with the quantum projector frame. The inverse
loop contributes the negative pure Taylor series multiplied on the left
by the classical inverse leg at the output projector.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicLegVariation

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveElliptic (moving linear_constant linear_coefficient)
open PrimitiveBlowupPacket (forward_fst forward_snd)
open PrimitiveQuadraticLoop (constantOne constantTwo primitiveOne primitiveTwo)
open PrimitiveCubicLoop (dualQuadratic dualCubic_constant dualCubic_coefficient)
open PrimitiveTaylorTranslation (offDiagonal withTranslation)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (leg cubicLog)
open GiventalNovikovGraphAction (coeffAt factors leg_zero)
open GiventalNovikovEdge (project)

variable (X : SurfaceTarget)
local notation "π" => exportHom X Coefficient
local notation "J" => factors (certified_three X)
local notation "c" => fun i ↦ leg (bernoulliOne X i) (cubicLog X i)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)

/-- Before multiplying by a moving state, the constant term is diagonal
and the primitive term is a convolution in the cotangent power. -/
private theorem entry (p : ℕ) (hp : p ≤ 3) (i k : Index X) :
    (J).leg p i (Pi.single k 1) =
      π ⟨if i = k then c i p else 0, fun t ↦
        -(∑ l ∈ Finset.range p, c i (p - (l + 1)) * offDiagonal X t (l + 1) i k)⟩ := by
  obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  · rw [leg_zero, Pi.single_apply]
    simp only [leg, Finset.range_zero, Finset.sum_empty, neg_zero]
    by_cases h : i = k
    · rw [if_pos h, map_one, if_pos h]
      exact (π).map_one.symm
    · rw [if_neg h, map_zero, if_neg h]
      exact (π).map_zero.symm
  · rw [leg_three_one, ← map_neg]
    apply congrArg (π)
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_neg, linear_constant, diagonal_apply,
        TrivSqZeroExt.fst_mk, leg, neg_ite, neg_zero]
    funext t
    simp only [TrivSqZeroExt.snd_neg, Pi.neg_apply, linear_coefficient, Pi.zero_apply,
      linear_eq_offDiagonal, TrivSqZeroExt.snd_mk, Finset.range_one, Finset.sum_singleton,
      Nat.zero_add, Nat.sub_self, leg, one_mul]
  · rw [leg_three_two]
    apply congrArg (π)
    apply TrivSqZeroExt.ext
    · simp only [dualQuadratic, constantOne, constantTwo, primitiveOne, primitiveTwo,
        Matrix.add_apply, Matrix.sub_apply, diagonal_mul, PrimitiveLoopTranslation.coefficient,
        PrimitiveTaylorTranslation.coefficient, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero, add_zero, sub_zero,
        diagonal_apply, apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_mk, leg]
    funext t
    simp only [dualQuadratic, constantOne, constantTwo, primitiveOne, primitiveTwo,
      Matrix.add_apply, Matrix.sub_apply, diagonal_mul, PrimitiveLoopTranslation.coefficient,
      PrimitiveTaylorTranslation.coefficient, ← PrimitiveElliptic.linear_translation,
      withTranslation, sub_self, diagonal_zero', Matrix.zero_apply, add_zero, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, zero_add,
      diagonal_apply, apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.snd_zero, ite_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, linear_eq_offDiagonal, TrivSqZeroExt.snd_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
      Nat.reduceSub, leg]
    ring
  · rw [leg_three, ← map_neg]
    apply congrArg (π)
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_neg, dualCubic_constant, diagonal_apply,
        TrivSqZeroExt.fst_mk, leg, neg_ite, neg_zero]
    funext t
    simp only [TrivSqZeroExt.snd_neg, Pi.neg_apply, dualCubic_coefficient, linear_eq_offDiagonal,
      TrivSqZeroExt.snd_mk, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.reduceAdd, Nat.reduceSub, leg]
    ring

variable (d : Fin (count X))
local notation "α" => direction X d

/-- The primitive coefficient of the submitted leg on a surface basis state,
with the motion of the restriction column and the signed inverse-loop term. -/
theorem leg_curve (p : ℕ) (hp : p ≤ 3) (i j : Index X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).leg p i (forwardSeries X *ᵥ Pi.single j 1)) =
      c i p * moving X α ((R).col j) i -
      ∑ l ∈ Finset.range p, c i (p - (l + 1)) *
        ∑ k, offDiagonal X α (l + 1) i k * R k j := by
  rw [mulVec_single_one]
  conv_lhs =>
    arg 2
    unfold factors
    simp only [← GiventalGraphNode.leg_projector (certified_three X), entry X p hp,
      col_apply, project, forwardSeries, mk_representative, ← map_mul, ← map_sum]
  rw [PrimitiveCubicMarkedLeg.exported]
  simp only [TrivSqZeroExt.snd_sum, Finset.sum_apply, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk, op_smul_eq_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, forward_fst, forward_snd, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_neg,
    ← sub_eq_add_neg]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, sub_right_inj]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end AxiomaticGW.GKM.PrimitiveCubicLegVariation

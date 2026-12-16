/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPacketEdge
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
import AxiomaticGW.GKM.Fixtures.PrimitiveEdgeBivector

/-! # Primitive colour changes on a cubic packet edge

The two classical inverse legs dress the pure divided difference. Its second
flag carries the alternating sign. Distinct endpoint colours force the constant
term of the edge to vanish, so the metric contributes only its classical part.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEdgeSeries

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveNovikovWindow
open PrimitiveElliptic (linearMatrix linear_constant linear_coefficient)
open PrimitiveQuadraticLoop (Mat constantOne constantTwo primitiveOne primitiveTwo)
open PrimitiveCubicLoop (dualQuadratic)
open PrimitiveCubicPacketEdge (axis_curve mixed_curve inverseWeight)
open PrimitiveCubicMarkedLeg (exported)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (leg cubicLog)
open PrimitiveTaylorTranslation (offDiagonal withTranslation)
open GiventalNovikovGraphAction (coeffAt factors)
open GiventalNovikovEdge (project)

variable (X : SurfaceTarget) (d : Fin (count X))
local notation "α" => direction X d
local notation "π" => exportHom X Coefficient
local notation "J" => factors (certified_three X)
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "c" => fun i ↦ leg (bernoulliOne X i) (cubicLog X i)

-- Transfer the raised pure Taylor entry to the opposite end of the node.
private theorem reverse (r : ℕ) (i j : Index X) :
    e i * offDiagonal X α (r + 1) j i =
      e j * ((-1) ^ r * offDiagonal X α (r + 1) i j) := by
  let u := fun t ↦ offDiagonal X t (r + 1) *ᵥ 1
  have h := congrArg (fun M : Mat X ↦ (M i j).snd α)
    (PrimitiveEdgeBivector.flag_swap X r 0 u (fun _ ↦ Or.inr rfl))
  simp only [transpose_apply, PrimitiveEdgeBivector.flagCoefficient_direction,
    SemisimpleCalibration.request_eq, Nat.zero_add, u, withTranslation, sub_self,
    diagonal_zero', add_zero, pow_zero, one_mul] at h
  rw [h, mul_left_comm]

private theorem raised (z : Scalars Coefficient (Direction X)) (hz : z.fst = 0)
    (j : Index X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ (π (z * inverseWeight X j)) = e j * z.snd α := by
  rw [exported, TrivSqZeroExt.snd_mul, hz, zero_smul, zero_add, op_smul_eq_smul, Pi.smul_apply,
    smul_eq_mul, inverseWeight, inverseNorm, TrivSqZeroExt.fst_mk, SemisimpleCalibration.request_eq]

private theorem axis (p : ℕ) (hp : p ≤ 2) (i j : Index X) (hij : i ≠ j) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge p 0 i j) =
      e j * ∑ l ∈ Finset.range (p + 1), c i (p - l) * offDiagonal X α (l + 1) i j := by
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  · have hz : (linearMatrix X 0 i j).fst = 0 := by
      rw [linear_constant, diagonal_apply_ne _ hij]
    rw [GiventalCubicEdge.axis, leg_three_one, neg_neg, project, seriesInverseNorm,
      mk_representative, ← map_mul, raised X d _ hz, linear_coefficient, Pi.zero_apply,
      linear_eq_offDiagonal]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, leg, one_mul]
  · have hz : (-dualQuadratic X i j).fst = 0 := by
      simp only [dualQuadratic, constantOne, constantTwo, primitiveOne, primitiveTwo,
        Matrix.add_apply, Matrix.sub_apply, diagonal_mul, diagonal_apply_ne _ hij,
        PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient,
        TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero,
        zero_add, sub_zero, neg_zero]
    rw [GiventalCubicEdge.axis, leg_three_two, project, seriesInverseNorm, mk_representative,
      ← map_neg, ← map_mul, raised X d _ hz]
    simp only [dualQuadratic, constantOne, constantTwo, primitiveOne, primitiveTwo,
      Matrix.add_apply, Matrix.sub_apply, diagonal_mul, diagonal_apply_ne _ hij,
      PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient,
      ← PrimitiveElliptic.linear_translation, withTranslation, sub_self, diagonal_zero',
      add_zero, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, op_smul_eq_smul, zero_smul, zero_add, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, linear_eq_offDiagonal, Matrix.zero_apply,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.reduceAdd, Nat.reduceSub, leg]
    ring
  · rw [axis_curve, diagonal_apply_ne _ hij, zero_mul, zero_add, linear_eq_offDiagonal]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
      Nat.reduceSub, leg]
    ring

/-- For distinct fixed points, the actual edge coefficient is the convolution
of the classical inverse legs with the oriented primitive divided difference. -/
theorem edge_curve (p q : ℕ) (hd : p + q + 1 ≤ 3) (i j : Index X) (hij : i ≠ j) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge p q i j) =
      e j * ∑ l ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (q + 1),
        c i (p - l) * c j (q - r) * ((-1) ^ r * offDiagonal X α (l + r + 1) i j) := by
  by_cases hq : q = 0
  · subst q
    rw [axis X d p (by omega) i j hij]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.add_zero,
      leg, pow_zero, mul_one, one_mul]
  by_cases hp : p = 0
  · subst p
    rw [(J).swap 0 q hd, axis X d q (by omega) j i hij.symm]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.zero_add, leg, one_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm, reverse, mul_left_comm]
  obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
  rw [mixed_curve, diagonal_apply_ne _ hij, zero_mul, zero_add, linear_eq_offDiagonal]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
    Nat.reduceSub, leg]
  ring

end AxiomaticGW.GKM.PrimitiveCubicEdgeSeries

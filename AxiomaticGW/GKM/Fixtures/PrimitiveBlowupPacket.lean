/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveClassicalGraph

/-! # Coordinates for replaying native primitive surface packets

At a minimal positive energy the backward matrix has first-order term
minus the classical inverse applied to the infinitesimal change of spectrum.
The genus-one normalization supplies zero on the diagonal of the moving loop.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveBlowupPacket
open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open SemisimpleCalibration PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index Direction)
open GenusTwoPrimitiveQuartic (PrimitiveScalars toricBasis)
variable (X : SurfaceTarget)

theorem representative_curve (a : Scalars Coefficient (Direction X)) (d : Fin (count X)) :
    representative X Coefficient a (curve X d) = a.snd (direction X d) := by
  exact congrFun (congrArg TrivSqZeroExt.snd (extract_extend X Coefficient
    (restrictDirections X Coefficient a))) d

theorem forward_fst (i j : Index X) : (forward X i j).fst = (request X).restrictions i j := by
  change ((forward X).col j i).fst = _
  rw [forward_col, GenusTwoPrimitiveQuartic.toricBasis_apply]
  rfl

theorem forward_snd (i j : Index X) (d : Direction X) : (forward X i j).snd d =
    PrimitiveElliptic.moving X d ((request X).restrictions.col j) i := by
  change ((forward X).col j i).snd d = _
  rw [forward_col, GenusTwoPrimitiveQuartic.toricBasis_apply]
  exact congrFun (PrimitiveElliptic.spectrum_coefficient X d _) i

private theorem flat_single (j : Index X) :
    (Pi.single j 1 : Index X → PrimitiveScalars X) = flat (Pi.single j 1) := by
  classical
  funext i
  by_cases h : i = j
  · subst i; simp [flat]
  · simp [flat, h]

theorem backward_fst (i j : Index X) : (backward X i j).fst = (tables X).inverse i j := by
  change (((algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (tables X).inverse *ᵥ
    interpolate (request X).euler (presentation X).pairs (presentation X).weights
      (Pi.single j 1)) i).fst = _
  rw [flat_single]
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl,
    map_apply, interpolate, flat, Pi.single_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    Pi.zero_apply, zero_sub, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mk,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem backward_snd (i j : Index X) (d : Direction X) : (backward X i j).snd d =
    -∑ k, (tables X).inverse i k * PrimitiveElliptic.moving X d (Pi.single j 1) k := by
  change (((algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (tables X).inverse *ᵥ
    interpolate (request X).euler (presentation X).pairs (presentation X).weights
      (Pi.single j 1)) i).snd d = _
  rw [flat_single]
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl,
    map_apply, interpolate, flat, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Pi.zero_apply,
    zero_sub, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mk,
    TrivSqZeroExt.fst_mk, smul_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_neg, PrimitiveElliptic.moving, ← Finset.sum_neg_distrib]
  rfl

theorem loop_snd (i j : Index X) (d : Direction X) :
    (PrimitiveElliptic.linearMatrix X 0 i j).snd d =
      if i = j then 0 else -PrimitiveElliptic.moving X d (Pi.single j 1) i / gap X d i j := by
  rw [PrimitiveElliptic.linear_coefficient]
  by_cases h : i = j
  · subst j
    rw [PrimitiveElliptic.linear_diagonal, if_pos rfl]
    rfl
  · rw [if_neg h, PrimitiveElliptic.linear, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
      add_zero, PrimitiveLoopTranslation.offDiagonal, if_neg h]
    have eq := (projector_transition X d i j h).2
    rw [projector_coefficient, Pi.neg_apply] at eq
    exact eq

theorem metric_classical (i j : Index X) :
    (∑ k, (request X).restrictions k i * ((request X).euler k)⁻¹ *
      (request X).restrictions k j) = (tables X).metric i j := by
  have h := congrArg TrivSqZeroExt.fst (forward_metric X i j)
  simpa only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, forward_fst,
    FirstOrderFixedPoints.norm, TrivSqZeroExt.fst_mk, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.fst_inl] using h

theorem translation_two (i : Index X) (b : X.Curve) :
    GiventalNovikovJet.linearTranslation X.effective (seriesLoop X) 2 i b =
      ∑ j, seriesLoop X i j b := by
  change NovikovSeries.coeff X.effective b (∑ j, seriesLoop X i j * 1) = _
  simp only [mul_one, map_sum, NovikovSeries.coeff_apply]

end AxiomaticGW.GKM.PrimitiveBlowupPacket

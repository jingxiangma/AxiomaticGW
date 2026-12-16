/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovQuadratic
public import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop

/-! # A certified second-order jet over the first positive energy window

The bounded projection is a ring homomorphism because each retained positive
curve is primitive. The quadratic symplectic condition and cubic translation
include the cross terms between the classical and positive coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients SemisimpleCalibration FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (quadraticLoop quadraticTranslation energyIdeal)
open PrimitiveQuadraticLoop (quadratic)

variable (X : SurfaceTarget)

/-- The full order-two series with zero padding outside the retained curve classes. -/
def quadraticSeries (i j : Index X) : NovikovSeries X.effective Coefficient :=
  representative X Coefficient (quadratic X i j)

theorem quadratic_zero (i j : Index X) :
    quadraticSeries X i j 0 =
      diagonal (fun k ↦ EllipticClassicalDiagonal.diagonal X k ^ 2 / 2) i j := by
  rw [quadraticSeries, representative_zero, PrimitiveQuadraticLoop.quadratic_constant]

theorem quadratic_curve (d : Fin (count X)) (i j : Index X) :
    quadraticSeries X i j (curve X d) =
      PrimitiveElliptic.linear X (direction X d) 0 i j * EllipticClassicalDiagonal.diagonal X j +
        PrimitiveTaylorTranslation.offDiagonal X (direction X d) 2 i j := by
  rw [quadraticSeries, PrimitiveBlowupPacket.representative_curve,
    PrimitiveQuadraticLoop.quadratic_coefficient]

private theorem projected_gram : (exportHom X Coefficient).mapMatrix (presentation X).gram =
    diagonal (fun i ↦ Ideal.Quotient.mk (energyIdeal X.effective (bound X)) (seriesNorm X i)) := by
  have hg : (presentation X).gram = diagonal (norm (presentation X).request.euler
      (presentation X).pairs (presentation X).weights) := by
    funext i j
    exact (presentation X).projector_metric i j
  rw [hg]
  funext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, diagonal_apply, seriesNorm,
    mk_representative, apply_ite (exportHom X Coefficient), map_zero]

/-- Every effective coefficient in the first positive window satisfies both
metric equations and the flat-unit condition through translation order three. -/
theorem certified_two :
    GiventalNovikovJet.Certified X.effective (bound X) 2 (seriesNorm X) (seriesInverseNorm X)
      (quadraticLoop X.effective (seriesLoop X) (quadraticSeries X))
      (quadraticTranslation X.effective (seriesLoop X) (quadraticSeries X)) := by
  apply GiventalNovikovJet.certified_quadratic
  · intro i
    rw [← map_one (Ideal.Quotient.mk _), GiventalNovikovJet.quotient_eq_iff]
    intro b hb
    exact ((certified X).inverseMetric b hb i).trans (GiventalNovikovJet.coeff_one _ _).symm
  · intro i j
    have h := loop_selfAdjoint X
    rw [projected_gram] at h
    have e := congrFun (congrFun h i) j
    rw [diagonal_mul, mul_diagonal, transpose_apply] at e
    simpa only [loop, seriesLoop, map_mul, mk_representative, RingHom.mapMatrix_apply,
      Matrix.map_apply] using e
  · intro i j
    have h := congrArg ((exportHom X Coefficient).mapMatrix (m := Index X))
      (PrimitiveQuadraticLoop.metric X)
    rw [map_add, map_mul, map_mul, map_mul, map_mul, projected_gram] at h
    have e := congrFun (congrFun h i) j
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.mul_apply] at e
    simpa only [mul_diagonal, seriesLoop, quadraticSeries, map_add, map_mul, map_sum,
      mk_representative, RingHom.mapMatrix_apply, Matrix.map_apply, transpose_apply] using e

end AxiomaticGW.GKM.PrimitiveNovikovWindow

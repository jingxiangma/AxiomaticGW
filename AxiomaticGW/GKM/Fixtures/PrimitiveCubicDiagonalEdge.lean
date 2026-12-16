/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPacketEdge

/-! # The primitive variation of a diagonal cubic edge

In the normalized packet the pure Taylor coefficients have zero diagonal.
Consequently the only variation of a same-colour node comes from the
inverse norm. The identity holds without dividing by the classical edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicDiagonalEdge

open EquivariantCoefficients FirstOrderFixedPoints Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveElliptic (moving linear_diagonal linear_coefficient)
open PrimitiveQuadraticLoop (constantOne constantTwo primitiveOne primitiveTwo)
open PrimitiveCubicLoop (dualQuadratic dualCubic_coefficient)
open PrimitiveCubicPacketEdge (inverseWeight)
open PrimitiveTaylorTranslation (offDiagonal withTranslation)
open GiventalNovikovGraphAction (coeffAt factors)
open GiventalNovikovClassical (zeroCoeff)
open GiventalNovikovEdge (project)

variable (X : SurfaceTarget) (d : Fin (count X))
local notation "α" => direction X d
local notation "π" => exportHom X Coefficient
local notation "J" => factors (certified_three X)
local notation "z" => zeroCoeff X.effective (K := Coefficient) (bound X)

private theorem raised (i : Index X) (x : Scalars Coefficient (Direction X)) (hx : x.snd α = 0) :
    coeffAt ⟨curve X d, curve_mem X d⟩ (π (x * inverseWeight X i)) =
      2 * moving X α (Pi.single i 1) i * z (π (x * inverseWeight X i)) := by
  have hz (y : Scalars Coefficient (Direction X)) : z (π y) = y.fst := by
    rw [← mk_representative]
    exact representative_zero X y
  rw [PrimitiveCubicMarkedLeg.exported, hz, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]
  simp only [inverseWeight, inverseNorm, SemisimpleCalibration.request_eq, moving,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, op_smul_eq_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, mul_zero, add_zero]
  ring

private theorem axis (p : ℕ) (hp : p ≤ 2) (i : Index X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge p 0 i i) =
      2 * moving X α (Pi.single i 1) i * z ((J).edge p 0 i i) := by
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  · rw [GiventalCubicEdge.axis, leg_three_one, neg_neg, project, seriesInverseNorm,
      mk_representative, ← map_mul]
    apply raised
    simp only [linear_coefficient, linear_diagonal, Pi.zero_apply]
  · rw [GiventalCubicEdge.axis, leg_three_two, project, seriesInverseNorm, mk_representative,
      ← map_neg, ← map_mul]
    apply raised
    simp only [dualQuadratic, constantOne, constantTwo, primitiveOne, primitiveTwo,
      Matrix.add_apply, Matrix.sub_apply, diagonal_mul, diagonal_apply_eq,
      PrimitiveLoopTranslation.coefficient, PrimitiveTaylorTranslation.coefficient,
      ← PrimitiveElliptic.linear_translation, withTranslation, sub_self, diagonal_zero',
      add_zero, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, smul_zero,
      zero_add, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, linear_diagonal, Pi.zero_apply,
      offDiagonal, if_true, Matrix.zero_apply, neg_zero]
  · rw [PrimitiveCubicPacketEdge.axis]
    apply raised
    simp only [dualCubic_coefficient, linear_diagonal, Pi.zero_apply, offDiagonal, if_true,
      mul_zero, sub_zero, add_zero]

/-- At every retained bidegree the diagonal edge acquires exactly the
relative variation of the inverse metric, including the mixed bidegree. -/
theorem edge_curve (p q : ℕ) (hd : p + q + 1 ≤ 3) (i : Index X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge p q i i) =
      2 * moving X α (Pi.single i 1) i * z ((J).edge p q i i) := by
  by_cases hq : q = 0
  · subst q
    exact axis X d p (by omega) i
  by_cases hp : p = 0
  · subst p
    rw [(J).swap 0 q hd]
    exact axis X d q (by omega) i
  obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
  rw [PrimitiveCubicPacketEdge.mixed]
  apply raised
  simp only [PrimitiveCubicMixed.primitive, linear_diagonal, Pi.zero_apply, offDiagonal, if_true,
    mul_zero, add_zero, sub_zero]

end AxiomaticGW.GKM.PrimitiveCubicDiagonalEdge

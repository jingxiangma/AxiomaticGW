/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedLeg
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMixed
public import AxiomaticGW.GKM.GiventalCubicEdge

/-! # The cubic edge of the composed graph action

Contract the submitted inverse legs in the moving metric of the same
packet. The two bidegrees distinguish the signs of the divided difference
and the row and column locations of the classical factors.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicPacketEdge

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open SemisimpleCalibration (presentation request_eq)
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCubicLoop (dualCubic dualQuadratic cubic dualCubic_constant dualCubic_coefficient)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveElliptic (linearMatrix linear moving)
open PrimitiveTaylorTranslation (offDiagonal)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (cubicLog)
open GiventalNovikovGraphAction (coeffAt factors)
open GiventalNovikovEdge (project)
open PrimitiveCubicMarkedLeg (exported)
open PrimitiveCubicMixed renaming kernel → mixedKernel

variable (X : SurfaceTarget) (d : Fin (count X)) (i j : Index X)
local notation "α" => direction X d
local notation "π" => exportHom X Coefficient
local notation "J" => factors (certified_three X)
local notation "B" => presentation X
local notation "L" => linearMatrix X 0
local notation "e" => StateSpaceCertificate.Request.euler (request X)

/-- The inverse norm before projection to the retained curve directions. -/
abbrev inverseWeight := inverseNorm (B).request.euler (B).pairs (B).weights

local notation "v" => inverseWeight X

/-- Move the inverse norm across the linear leg before contracting the two flags. -/
private theorem transport :
    v i * L j i = L i j * v j := by
  have h := (B).gram_mul_inverse
  have h' := mul_eq_one_comm.mp h
  have ha := congrArg (fun A ↦ (B).inverseGram * A * (B).inverseGram)
    (PrimitiveElliptic.linear_selfAdjoint X 0)
  have ht : L * (B).inverseGram = (B).inverseGram * (L).transpose := by
    simpa only [← Matrix.mul_assoc (B).inverseGram (B).gram, h', one_mul,
      Matrix.mul_assoc, h, mul_one] using ha
  have he := congrFun (congrFun ht i) j
  rw [BlowupQuantumIdempotents.Presentation.inverseGram, mul_diagonal, diagonal_mul,
    transpose_apply] at he
  exact he.symm

/-- The edge with powers two and zero is the cubic adjoint with its second index raised. -/
theorem axis :
    (J).edge 2 0 i j = π (dualCubic X i j * v j) := by
  rw [GiventalCubicEdge.axis, leg_three, neg_neg, map_mul]
  exact congrArg (π (dualCubic X i j) * ·) (mk_representative X Coefficient _)

/-- Exchanging the two flags also exchanges the two projector indices. -/
theorem reverse_axis :
    (J).edge 0 2 i j = π (dualCubic X j i * v i) := by
  rw [(J).swap 0 2 (by decide), axis]

/-- Both nonconstant flags contribute. The moving metric in the middle
is transported to the second end before using the cubic identity. -/
theorem mixed :
    (J).edge 1 1 i j = π (mixedKernel X i j * v j) := by
  have hk : mixedKernel X = dualQuadratic X * L - dualCubic X := by
    rw [mixedKernel, sub_eq_sub_iff_add_eq_add]
    exact (PrimitiveCubicLoop.mixed X).symm.trans (add_comm _ _)
  rw [GiventalCubicEdge.mixed, leg_three, hk, Matrix.sub_apply]
  simp only [leg_three_one, leg_three_two, project, seriesInverseNorm, mk_representative,
    ← map_neg, ← map_mul, ← map_sum, ← map_add]
  apply congrArg (π)
  rw [sub_mul, Matrix.mul_apply, Finset.sum_mul, sub_eq_add_neg]
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
  apply congrArg (· + _)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, transport, ← mul_assoc]

/-- The inverse metric varies on a diagonal entry, even if the primitive
loop has zero diagonal. -/
private theorem raised (A : Mat X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ (π (A i j * v j)) =
      (A i j).fst * (2 * e j * moving X α (Pi.single j 1) j) +
        e j * (A i j).snd α := by
  rw [exported, TrivSqZeroExt.snd_mul]
  simp only [inverseWeight, inverseNorm, request_eq, moving, TrivSqZeroExt.fst_mk,
    TrivSqZeroExt.snd_mk, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The cubic axis in a retained curve, including variation of the inverse norm. -/
theorem axis_curve :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge 2 0 i j) =
      Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 3 / 6 + cubicLog X k) i j *
        (2 * e j * moving X α (Pi.single j 1) j) +
      e j * (offDiagonal X α 3 i j - bernoulliOne X i * offDiagonal X α 2 i j +
        bernoulliOne X i ^ 2 / 2 * linear X α 0 i j) := by
  rw [axis, raised, dualCubic_constant, dualCubic_coefficient]

/-- In the mixed bidegree the pure third coefficient has the opposite
sign and the two Bernoulli factors belong to opposite sides of the node. -/
theorem mixed_curve :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).edge 1 1 i j) =
      Matrix.diagonal (fun k ↦ bernoulliOne X k ^ 3 / 3 - cubicLog X k) i j *
        (2 * e j * moving X α (Pi.single j 1) j) +
      e j * (bernoulliOne X i * bernoulliOne X j * linear X α 0 i j +
        (bernoulliOne X i - bernoulliOne X j) * offDiagonal X α 2 i j -
          offDiagonal X α 3 i j) := by
  rw [mixed, raised, PrimitiveCubicMixed.classical, PrimitiveCubicMixed.primitive]

end AxiomaticGW.GKM.PrimitiveCubicPacketEdge

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWindow
public import AxiomaticGW.GKM.GiventalGraphNode

/-! # The inverse leg of the primitive cubic packet

Taking the metric adjoint moves the classical factor from the input column
to the output row. The cubic sign comes from evaluation at the negative
cotangent variable. Both steps retain the moving projector norms.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients SemisimpleCalibration FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index)
open PrimitiveQuadraticLoop (Mat)
open GiventalNovikovJet (cubicLoop)
open GiventalNovikovEdge (inverseLeg project)
open GiventalNovikovGraphAction (factors)

variable (X : SurfaceTarget)

-- Cancel the two moving metric factors only after taking the adjoint.
private theorem projected_adjoint (n : ℕ) (A B : Mat X)
    (h : A.transpose * (presentation X).gram = (presentation X).gram * B) (i j : Index X) :
    project X.effective (bound X) (seriesInverseNorm X i) *
      ((-1 : Window X Coefficient) ^ n *
        project X.effective (bound X) (representative X Coefficient (A j i))) *
      project X.effective (bound X) (seriesNorm X j) =
        (-1 : Window X Coefficient) ^ n * exportHom X Coefficient (B i j) := by
  let S := presentation X
  have hg : S.gram = diagonal (norm S.request.euler S.pairs S.weights) :=
    funext fun k ↦ funext fun l ↦ S.projector_metric k l
  rw [hg] at h
  have e := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul, transpose_apply] at e
  simp only [project, seriesNorm, seriesInverseNorm, mk_representative]
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, ← map_mul, mul_comm (inverseNorm ..),
    norm_mul_inverseNorm _ _ _ S.euler_ne, map_one, one_mul]

/-- The first inverse leg is the negative of the normalized linear loop. -/
theorem leg_three_one (i j : Index X) :
    (factors (certified_three X)).leg 1 i (Pi.single j 1) =
      -exportHom X Coefficient (PrimitiveElliptic.linearMatrix X 0 i j) := by
  rw [GiventalGraphNode.leg_projector]
  refine (projected_adjoint X 1 _ _ (PrimitiveElliptic.linear_selfAdjoint X 0).symm i j).trans ?_
  ring

/-- The second inverse leg is the unsigned quadratic adjoint in the same moving frame. -/
theorem leg_three_two (i j : Index X) :
    (factors (certified_three X)).leg 2 i (Pi.single j 1) =
      exportHom X Coefficient (PrimitiveCubicLoop.dualQuadratic X i j) := by
  rw [GiventalGraphNode.leg_projector]
  refine (projected_adjoint X 2 _ _ (PrimitiveCubicLoop.quadratic_adjoint X) i j).trans ?_
  ring

/-- Entrywise signed adjoint of the third loop coefficient, projected to the
same finite-energy ring as the graph factors. -/
theorem inverseLeg_three (i j : Index X) :
    inverseLeg X.effective (bound X) (seriesNorm X) (seriesInverseNorm X)
      (cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)) 3 i j =
      -exportHom X Coefficient (PrimitiveCubicLoop.dualCubic X i j) := by
  refine (projected_adjoint X 3 _ _ (PrimitiveCubicLoop.cubic_adjoint X) i j).trans ?_
  ring

/-- The actual graph leg on one projector selects the corresponding column
of the signed cubic adjoint. -/
theorem leg_three (i j : Index X) :
    (factors (certified_three X)).leg 3 i (Pi.single j 1) =
      -exportHom X Coefficient (PrimitiveCubicLoop.dualCubic X i j) := by
  rw [GiventalGraphNode.leg_projector, inverseLeg_three]

end AxiomaticGW.GKM.PrimitiveNovikovWindow

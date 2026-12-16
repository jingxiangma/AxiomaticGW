/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAdjoint
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint

/-! # Extracting the cubic inverse leg in the submitted surface frame

A flat insertion first passes through the moving restriction matrix.
The primitive coefficient on a leg therefore has two summands. One
differentiates the inverse loop, the other the input state.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMarkedLeg

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCubicLoop (dualCubic dualCubic_constant dualCubic_coefficient)
open PrimitiveBlowupPacket (representative_curve forward_fst forward_snd)
open PrimitiveTaylorTranslation (offDiagonal)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (cubicLog)
open GiventalNovikovGraphAction (coeffAt coeffAt_project factors)
open GiventalNovikovEdge (project)

variable (X : SurfaceTarget) (d : Fin (count X)) (i j : Index X)
local notation "α" => direction X d
local notation "π" => exportHom X Coefficient
local notation "J" => factors (certified_three X)

/-- Read a coefficient from the actual finite-energy quotient by the submitted vector. -/
theorem exported (x : Scalars Coefficient (Direction X)) :
    coeffAt ⟨curve X d, curve_mem X d⟩ (π x) = x.snd α := by
  rw [← mk_representative]
  exact (coeffAt_project _ _).trans (representative_curve X x d)

/-- The individual inverse-leg column retains the output-row Bernoulli coefficients. -/
theorem projector :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).leg 3 i (Pi.single j 1)) =
      -(offDiagonal X α 3 i j - bernoulliOne X i * offDiagonal X α 2 i j +
        bernoulliOne X i ^ 2 / 2 * PrimitiveElliptic.linear X α 0 i j) := by
  rw [leg_three, ← map_neg, exported, TrivSqZeroExt.snd_neg, Pi.neg_apply,
    dualCubic_coefficient]

/-- The graph leg before coefficient extraction, for an ordered surface basis element. -/
theorem transported :
    (J).leg 3 i (forwardSeries X *ᵥ Pi.single j 1) =
      π (-((dualCubic X * forward X) i j)) := by
  rw [mulVec_single_one, Matrix.mul_apply, ← Finset.sum_neg_distrib, map_sum]
  simp only [factors, inverseLeg_three, col_apply, project, forwardSeries, mk_representative]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_neg, ← map_mul, neg_mul]

/-- At a moving surface insertion the classical cubic also acts on the
first variation of the restriction column. -/
theorem surface :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).leg 3 i (forwardSeries X *ᵥ Pi.single j 1)) =
      -((bernoulliOne X i ^ 3 / 6 + cubicLog X i) *
        PrimitiveElliptic.moving X α ((request X).restrictions.col j) i +
        ∑ k, (offDiagonal X α 3 i k - bernoulliOne X i * offDiagonal X α 2 i k +
          bernoulliOne X i ^ 2 / 2 * PrimitiveElliptic.linear X α 0 i k) *
            (request X).restrictions k j) := by
  rw [transported, exported, TrivSqZeroExt.snd_neg, Pi.neg_apply, Matrix.mul_apply]
  simp only [TrivSqZeroExt.snd_sum, Finset.sum_apply, TrivSqZeroExt.snd_mul,
    Pi.add_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, dualCubic_constant,
    dualCubic_coefficient, forward_fst, forward_snd, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm]

end AxiomaticGW.GKM.PrimitiveCubicMarkedLeg

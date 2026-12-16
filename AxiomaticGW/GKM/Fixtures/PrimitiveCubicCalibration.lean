/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails

/-! # Two-point comparison in the primitive cubic window

The inverse-loop coefficient at order `k+1` is determined by the two-point
fixed loci with ordered powers `(0,k)`. Lowering the output uses the accepted
equivariant metric. Identifying these fixed loci with the geometric two-point
invariants is a separate localization input. No grading on the localized
surface states is needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicCalibration

open EquivariantCoefficients EquivariantCalibrationReplay Matrix PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveEllipticAllPowers (column toric)
open SmallQuantumGeneratorComparison (state)

variable (X : SurfaceTarget) (d : Fin (count X))

/-- The lowered packet column is the one-edge localization sum in the toric basis. -/
theorem calibration (k : ℕ) (j : Index X) :
    (tables X).metric *ᵥ (PrimitivePacketTails.calibration X (k+1) (curve X d) (Pi.single j 1)) =
      (toric X (direction X d) k).col j := by
  rw [PrimitivePacketTails.calibration_column, column, mulVec_mulVec,
    (accepted X).metric_mul_inverse, one_mulVec]

/-- The lowered two-point identities determine the entire operator at this
curve and power, including on arbitrary linear combinations of insertions. -/
theorem calibration_eq_iff (k : ℕ) (S : Module.End Coefficient (Index X → Coefficient)) :
    S = PrimitivePacketTails.calibration X (k+1) (curve X d) ↔
      ∀ i j, ((tables X).metric *ᵥ S (Pi.single j 1)) i = toric X (direction X d) k i j := by
  constructor
  · rintro rfl i j
    exact congrFun (calibration X d k j) i
  · intro h
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    apply mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ (accepted X).metric_mul_inverse)
    rw [Pi.basisFun_apply, calibration]
    exact funext fun i ↦ h i j

/-- At the first inverse-loop power the raised entries specialize to the
independently reconstructed ordinary surface matrix. -/
theorem first_specializes (i j : Index X) :
    Specializes (PrimitivePacketTails.calibration X 1 (curve X d) (Pi.single j 1) i)
      (SurfaceDescendant.firstCalibrationMatrix X (curve X d) (state X i) (state X j)) := by
  apply PrimitivePacketTails.first_specializes X _ _ (curve_ne_zero X d)
  rw [bounded_frame]
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d))

end AxiomaticGW.GKM.PrimitiveCubicCalibration

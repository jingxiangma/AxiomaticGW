/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EquivariantCalibrationReplay
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # The classical window of an imported surface frame

The order-zero anticanonical window contains only the zero curve. Its
unique ordered splitting lets the accepted state-space identities certify
the actual Novikov frame using the submitted constant entries.
-/

@[expose] public section
namespace AxiomaticGW.GKM.SurfaceClassicalFrame

open EquivariantCoefficients EquivariantCalibrationReplay GiventalNovikovFrame
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (productCoeff)

/-- Certify the two change-of-basis matrices, metric and unit at energy zero.
No entries of the supplied series outside that window are constrained. -/
theorem certified (X : SurfaceTarget) (g : Index X → NovikovSeries X.effective Coefficient)
    (P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient))
    (u : Index X → NovikovSeries X.effective Coefficient)
    (hP : ∀ i j, P i j 0 = (request X).restrictions i j)
    (hQ : ∀ i j, Q i j 0 = (tables X).inverse i j)
    (hη : ∀ i j, η i j 0 = (tables X).metric i j)
    (hu : ∀ i, u i 0 = if i = (request X).unitIndex then 1 else 0)
    (hg : ∀ i, g i 0 = ((request X).euler i)⁻¹) :
    Certified X.effective 0 g P Q η u := by
  have only_zero (β) (hb : β ∈ X.effective.bounded 0) : β = 0 :=
    (X.effective.energy_eq_zero_iff β).mp
      (Nat.eq_zero_of_le_zero ((X.effective.mem_bounded _ _).mp hb))
  have h := accepted X
  have restrictions (i j) : P i j 0 = (tables X).restrictions i j := by
    rw [hP, h.restrictions_eq]
  constructor
  · intro β hb i j
    rw [only_zero β hb]
    simpa only [mulCoeff, productCoeff, X.effective.splittings_zero, Finset.sum_singleton,
      restrictions, hQ, true_and, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun h.restrictions_inverse i) j
  · intro β hb i j
    rw [only_zero β hb]
    simpa only [mulCoeff, productCoeff, X.effective.splittings_zero, Finset.sum_singleton,
      restrictions, hQ, true_and, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun h.inverse_restrictions i) j
  · intro β hb i
    rw [only_zero β hb]
    simpa only [productCoeff, X.effective.splittings_zero, Finset.sum_singleton, restrictions,
      hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.col_apply, Pi.one_apply] using congrFun h.unit_eq i
  · intro β hb i j
    rw [only_zero β hb, hη, h.metric_eq, Matrix.mul_apply]
    simp only [metricCoeff, productCoeff, X.effective.splittings_zero, Finset.sum_singleton,
      restrictions, hg, Matrix.mul_diagonal, Matrix.transpose_apply, h.euler_eq]

end AxiomaticGW.GKM.SurfaceClassicalFrame

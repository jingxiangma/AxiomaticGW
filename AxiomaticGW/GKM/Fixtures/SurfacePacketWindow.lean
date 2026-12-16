/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindowCongr
public import AxiomaticGW.GKM.Fixtures.SurfaceQuadraticWindow
public import AxiomaticGW.GKM.GiventalNovikovRestriction

/-! # Sewing for submitted surface calibrations

Recover the constant metric from the checked degree-zero frame. A longer
jet restricts to order two without changing the classes in this range.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceQuadratic

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open PrimitiveNovikovWindow (HandleGeometry UnitGeometry)

variable (X : SurfaceTarget) {E n : ℕ}
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)

include f in
/-- A constant surface metric is fixed by the Euler and restriction tables
at degree zero. The moving-frame certificate checks its other coefficients. -/
theorem constant_metric
    (hnorm : ∀ i, g i 0 = ((request X).euler i)⁻¹)
    (hP : ∀ i j, P i j 0 = (request X).restrictions i j)
    (hconst : ∀ i j β, β ≠ 0 → η i j β = 0) :
    η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Index X))
      (accepted X).flatPairing.form).map (NovikovSeries.C X.effective) := by
  rw [(accepted X).flatPairing_gram]
  funext i j β
  rw [Matrix.map_apply]
  by_cases hb : β = 0
  · subst β
    have hz : (0 : X.Curve) ∈ X.effective.bounded E := by
      rw [X.effective.mem_bounded, map_zero]
      exact Nat.zero_le _
    rw [NovikovSeries.coeff_C_zero, ← f.metric 0 hz i j, (accepted X).metric_eq,
      (accepted X).restrictions_eq, (accepted X).euler_eq, Matrix.mul_apply]
    simp only [GiventalNovikovFrame.metricCoeff, GiventalNovikovJet.productCoeff,
      X.effective.splittings_zero, Finset.sum_singleton, hnorm, hP, Matrix.mul_diagonal,
      Matrix.transpose_apply]
  · rw [hconst i j β hb]
    exact (NovikovSeries.coeff_C_ne X.effective hb _).symm

variable
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Index X))
      (accepted X).flatPairing.form).map (NovikovSeries.C X.effective))
    (hu : u = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i))
    {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}

include hη hu

/-- Keep the submitted jet in the statement, including any higher coefficients.
Only its order-two restriction is needed through dimension two. -/
theorem packet_laws (hn : 2 ≤ n) (G : GiventalSmallSplits.Geometry Z)
    (H : UnitGeometry G) (K : HandleGeometry G) :
    CurveClassWindow.Laws (D := X.effective) (E := E) (C := C) 2 (accepted X).flatPairing
      (Pi.single (request X).unitIndex 1)
      (fun l S _ _ β hb ↦ f.flatTensor jet β hb l (Z l S)) := by
  apply (laws X f (jet.restrictEnergy le_rfl hn) hη hu G H K).congr
  intro l S _ s β hb hd
  ext a
  rw [f.flatTensor_apply, f.flatTensor_apply]
  exact GiventalNovikovRestriction.surfaceClass_independent le_rfl f f
    (jet.restrictEnergy le_rfl hn) jet β hb s hd (hd.trans hn)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) _ _ _ (by intros; rfl)

end AxiomaticGW.GKM.SurfaceQuadratic

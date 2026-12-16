/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveNovikovWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveToricFrame
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Native surface insertions in the first positive energy window

Each column of the forward matrix is the spectrum of the corresponding toric
basis state. Both change-of-basis matrices are taken from the same equivalence.
The form on the original states is the classical equivariant metric. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open SemisimpleCalibration (presentation)
open BlowupQuantumIdempotents (Index Direction)
open GenusTwoPrimitiveQuartic (PrimitiveScalars toricBasis model model_pair)

variable (X : SurfaceTarget)

/-- Move from flat ordered surface insertions to the full primitive projector spectrum. -/
def basisChange :
    (Index X → PrimitiveScalars X) ≃ₗ[PrimitiveScalars X] (Index X → PrimitiveScalars X) :=
  (toricBasis X).equivFun.symm.trans (spectrumEquiv (request X).euler
    (presentation X).pairs (presentation X).weights)

def forward := LinearMap.toMatrix' (basisChange X).toLinearMap
def backward := LinearMap.toMatrix' (basisChange X).symm.toLinearMap

theorem basis_inverse :
    forward X * backward X = 1 ∧ backward X * forward X = 1 := by
  constructor
  · rw [forward, backward, ← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (show
      (basisChange X).toLinearMap.comp (basisChange X).symm.toLinearMap = LinearMap.id by
      apply LinearMap.ext
      exact (basisChange X).apply_symm_apply) |>.trans LinearMap.toMatrix'_id
  · rw [forward, backward, ← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (show
      (basisChange X).symm.toLinearMap.comp (basisChange X).toLinearMap = LinearMap.id by
      apply LinearMap.ext
      exact (basisChange X).symm_apply_apply) |>.trans LinearMap.toMatrix'_id

theorem forward_col (j : Index X) :
    (forward X).col j =
      spectrum (request X).euler (presentation X).pairs (presentation X).weights
        (toricBasis X j) := by
  have h : (toricBasis X).equivFun.symm (Pi.single j 1) = toricBasis X j := by
    apply (toricBasis X).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  funext i
  change spectrum _ _ _ ((toricBasis X).equivFun.symm (Pi.single j 1)) i = _
  rw [h]

theorem forward_unit :
    (forward X).col (request X).unitIndex = 1 := by
  rw [forward_col, GenusTwoPrimitiveQuartic.toricBasis_apply,
    ← (accepted X).restrictions_eq, (accepted X).unit_eq]
  exact spectrum_one _ _ _

theorem forward_metric (i j : Index X) :
    (∑ k, forward X k i * norm (request X).euler (presentation X).pairs
      (presentation X).weights k * forward X k j) =
      algebraMap Coefficient (PrimitiveScalars X) ((tables X).metric i j) := by
  let e := (request X).euler
  let p := (presentation X).pairs
  let w := (presentation X).weights
  let v (j : Index X) := spectrum e p w (toricBasis X j)
  have h := model_pair X i j
  change FixedPointAlgebra.counit (FirstOrderTFT.euler e p w
    (GenusTwoPrimitiveQuartic.euler_ne X)) (v i * v j) = _ at h
  rw [FixedPointAlgebra.counit_apply] at h
  change (∑ k, (forward X).col i k * norm e p w k * (forward X).col j k) = _
  rw [forward_col, forward_col]
  refine Eq.trans (Finset.sum_congr rfl (fun k _ ↦ ?_)) h
  change v i k * norm e p w k * v j k = norm e p w k * (v i k * v j k)
  ring

abbrev forwardSeries (i j : Index X) := representative X Coefficient (forward X i j)
abbrev backwardSeries (i j : Index X) := representative X Coefficient (backward X i j)

/-- The external surface frame's unshifted, ordered native metric. -/
def surfaceMetric (i j : Index X) := NovikovSeries.C X.effective ((tables X).metric i j)

/-- The surface unit insertion is the flat basis element specified in the request. -/
def surfaceUnit (i : Index X) : NovikovSeries X.effective Coefficient :=
  NovikovSeries.C X.effective (if i = (request X).unitIndex then 1 else 0)

private theorem mk_constant (a : Coefficient) :
    Ideal.Quotient.mk (GiventalNovikovJet.energyIdeal X.effective (bound X))
      (NovikovSeries.C X.effective a) =
      exportHom X Coefficient (algebraMap Coefficient (PrimitiveScalars X) a) := by
  apply (equiv X Coefficient).injective
  rw [equiv_mk, export_coordinates]
  apply TrivSqZeroExt.ext
  · exact NovikovSeries.coeff_C_zero X.effective a
  · funext d
    exact NovikovSeries.coeff_C_ne X.effective (curve_ne_zero X d) a

private theorem series_product (A B : Matrix (Index X) (Index X) (PrimitiveScalars X))
    (h : A * B = 1) (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X)) (i j : Index X) :
    GiventalNovikovFrame.mulCoeff X.effective (A.map (representative X Coefficient))
      (B.map (representative X Coefficient)) b i j = if b = 0 ∧ i = j then 1 else 0 := by
  let t := representative X Coefficient
  let π := Ideal.Quotient.mk (GiventalNovikovJet.energyIdeal (K := Coefficient)
    X.effective (bound X))
  have m : π ((A.map t * B.map t) i j) =
      π ((1 : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)) i j) := by
    change π.mapMatrix (A.map t * B.map t) i j = π.mapMatrix 1 i j
    rw [map_mul, map_one]
    have mapA (v : Matrix (Index X) (Index X) (PrimitiveScalars X)) :
        π.mapMatrix (v.map t) = (exportHom X Coefficient).mapMatrix v := by
      funext k l
      exact mk_representative X Coefficient _
    rw [mapA, mapA, ← map_mul, h, map_one]
  have e := (GiventalNovikovJet.quotient_eq_iff X.effective (bound X) _ _).mp m b hb
  change NovikovSeries.coeff X.effective b ((A.map t * B.map t) i j) = _ at e
  rw [Matrix.mul_apply, map_sum] at e
  refine e.trans ?_
  by_cases hij : i = j
  · subst j
    simp only [and_true, Matrix.one_apply_eq, GiventalNovikovJet.coeff_one]
  · rw [Matrix.one_apply_ne hij, if_neg (fun h ↦ hij h.2)]
    rfl

/-- The finite energy projector frame preserves the exact native surface metric and unit. -/
theorem frame :
    GiventalNovikovFrame.Certified X.effective (bound X) (seriesNorm X)
      (forwardSeries X) (backwardSeries X) (surfaceMetric X) (surfaceUnit X) where
  forwardInverse := series_product X _ _ (basis_inverse X).1
  inverseForward := series_product X _ _ (basis_inverse X).2
  unit := by
    intro b hb i
    let a := ∑ j, forwardSeries X i j * surfaceUnit X j
    have m : Ideal.Quotient.mk (GiventalNovikovJet.energyIdeal X.effective (bound X)) a = 1 := by
      simp only [a, surfaceUnit, forwardSeries, map_sum, map_mul, mk_representative, mk_constant]
      simp only [apply_ite, map_zero, map_one, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h := congrFun (forward_unit X) i
      change forward X i (request X).unitIndex = 1 at h
      rw [h, map_one]
    have e := (GiventalNovikovJet.quotient_eq_iff X.effective (bound X) a 1).mp
      (by simpa only [map_one] using m) b hb
    change NovikovSeries.coeff X.effective b (∑ j, forwardSeries X i j * surfaceUnit X j) = _ at e
    rw [map_sum, GiventalNovikovJet.coeff_one] at e
    exact e
  metric := by
    intro b hb i j
    let a := ∑ k, forwardSeries X k i * seriesNorm X k * forwardSeries X k j
    have m : Ideal.Quotient.mk (GiventalNovikovJet.energyIdeal X.effective (bound X)) a =
        Ideal.Quotient.mk _ (surfaceMetric X i j) := by
      simp only [a, forwardSeries, seriesNorm, surfaceMetric, map_sum, map_mul,
        mk_representative, mk_constant]
      have h := congrArg (exportHom X Coefficient) (forward_metric X i j)
      simpa only [map_sum, map_mul, SemisimpleCalibration.request_eq] using h
    have e := (GiventalNovikovJet.quotient_eq_iff X.effective (bound X) a _).mp m b hb
    change NovikovSeries.coeff X.effective b
      (∑ k, forwardSeries X k i * seriesNorm X k * forwardSeries X k j) = _ at e
    rw [map_sum] at e
    exact e

end AxiomaticGW.GKM.PrimitiveNovikovWindow

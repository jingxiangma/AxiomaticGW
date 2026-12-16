/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails

/-! # Descendant tails on every individual Mori generator

A positive tail at an indecomposable curve uses the entire generator.
Its two-point operator comes from the one-sheeted toric wall calculation.
In particular the ruling of the one-point blowup uses both of its walls.
No values on decomposable positive curves are asserted.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (column toric)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget)

private theorem generator_injective : Function.Injective (generator X) := by
  intro i j h
  by_contra hij
  have eq := congrFun h i
  simp only [generator, Pi.single_eq_same, Pi.single_eq_of_ne hij, one_ne_zero] at eq

/-- Calibration for generator requests. Power zero carries the identity
at the zero curve. Positive powers are extended by zero off the generators. -/
def calibration : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient)
  | 0, b => if b = 0 then LinearMap.id else 0
  | k + 1, b => ∑ d, if generator X d = b then
      (Matrix.of fun i j ↦ column X d k j i).mulVecLin else 0

/-- At inverse-loop power `k+1` the retained mark has cotangent power `k`. -/
theorem calibration_column (k : ℕ) (d : Direction X) (j : Index X) :
    calibration X (k+1) (generator X d) (Pi.single j 1) = column X d k j := by
  simp only [calibration, (generator_injective X).eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- The extension preserves the whole two-point operator on each generator
already present at the first positive energy. -/
theorem calibration_first (k : ℕ) (d : Fin (PrimitiveNovikovWindow.count X)) :
    calibration X k (PrimitiveNovikovWindow.curve X d) =
      PrimitivePacketTails.calibration X k (PrimitiveNovikovWindow.curve X d) := by
  cases k with
  | zero => rfl
  | succ k =>
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    rw [Pi.basisFun_apply, PrimitivePacketTails.calibration_column, PrimitiveNovikovWindow.curve,
      calibration_column]

/-- The geometric identification requires the lowered two-point localization
formula at the selected curve and the actual equivariant metric. -/
theorem calibration_eq_of_localization {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (k : ℕ) (d : Direction X)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ i j, U.invariant 0 (Fin 2) (generator X d) ![0, k] ![Pi.single i 1, Pi.single j 1] =
      toric X d k i j) :
    calibration X (k+1) (generator X d) =
      U.calibrationCoefficient (k+1) (generator X d) := by
  apply (Pi.basisFun Coefficient (Index X)).ext
  intro j
  rw [Pi.basisFun_apply, calibration_column]
  exact (PrimitiveEllipticAllPowers.calibration_of_localization X d U k j hmetric
    (fun i ↦ hloc i j)).symm

end AxiomaticGW.GKM.GeneratorProjection

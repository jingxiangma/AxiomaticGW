/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationSewing
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails
public import AxiomaticGW.GKM.Fixtures.IncomingCalibrationOperators

/-! # From the received S-operator to two-point GW theory

The incoming raised operator on each generator agrees with the explicit
one-sheeted wall calculation at inverse-loop powers one through three.
This includes both walls of the ruling
on F₁. Interpreting the operation geometrically requires the surface pairing
and the virtual pushforward at the lowered two-point entries.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.IncomingCalibrationOperators
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)

variable (X : SurfaceTarget) (m : Fin 3) (d : Direction X)

/-- Equality of linear maps on all insertions, for every incoming generator
and each retained power. No geometric localization hypothesis enters here. -/
theorem generator_eq :
    (operator X m d).mulVecLin = GeneratorProjection.calibration X (m.val+1) (generator X d) := by
  apply (Pi.basisFun Coefficient (Index X)).ext
  intro j
  rw [Pi.basisFun_apply, mulVecLin_apply, mulVec_single_one, GeneratorProjection.calibration_column,
    PrimitiveEllipticAllPowers.column_native, operator_eq]

open SemisimpleCalibration (fixedPaired lower_raised)
open CalibrationSpectrum (pull)

/-- The actual raised operators have the alternating transpose sign in the
submitted surface basis. This is the primitive symplectic coefficient. -/
theorem primitive_sewing :
    ((-1 : Coefficient)^(m.val+1)) • ((tables X).metric * operator X m d).transpose +
      (tables X).metric * operator X m d = 0 := by
  have h : ((-1 : Coefficient)^(m.val+1)) • (fixedPaired X m d).transpose +
      fixedPaired X m d = 0 := by
    funext i j
    exact SemisimpleCalibration.native_sewing X m d i j
  have hinv : (tables X).inverse * (request X).restrictions = 1 := by
    rw [← (accepted X).restrictions_eq, (accepted X).inverse_restrictions]
  have hp : paired X m d = pull (request X).restrictions (fixedPaired X m d) := by
    symm
    rw [fixedPaired, pull, pull]
    trans ((tables X).inverse * (request X).restrictions).transpose * paired X m d *
      ((tables X).inverse * (request X).restrictions)
    · simp only [transpose_mul, Matrix.mul_assoc]
    · rw [hinv, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [operator_eq, lower_raised, hp]
  simpa only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    using congrArg (pull (request X).restrictions) h

open CalibrationSewing

/-- For the held composite rows use the original left two-point form and
the incoming right operator. Every ordered splitting and power cut survives. -/
def interiorOperators (s : Row X) : Matrix (Index X) (Index X) Coefficient :=
  (s.cuts.map fun c ↦ (s.power.cuts.map fun k ↦
    ((-1 : Coefficient)^(k.1.val+1)) •
      ((paired X k.1 c.1).transpose * operator X k.2 c.2)).sum).sum

/-- The original inverse-metric contraction is preserved at every ordered cut. -/
theorem interior_eq (s : Row X) :
    interiorOperators X s = CalibrationSewing.interior s (tables X).inverseMetric := by
  simp only [interiorOperators, CalibrationSewing.interior, operator_eq,
    SemisimpleCalibration.raised]

/-- The nonlinear symplectic coefficient for every selected two-generator row,
including the interior E + E contribution on F₁. -/
theorem composite_sewing (r : Fin (rowCount X)) :
    endpoint X r + ((-1 : Coefficient)^(row X r).power.val) • (endpoint X r).transpose +
      interiorOperators X (row X r) = 0 := by
  rw [interior_eq]
  exact coefficient_zero X r

variable {η : SymmetricPerfectPairing Coefficient (Index X → Coefficient)}
    (S : TwoPointCalibration X.effective η)

/-- With the toric metric, equality to the received operator amounts to
the ordered two-point localization equations. Localized states carry no
ordinary virtual-dimension constraint over the character field. -/
theorem geometric_iff
    (hmetric : ∀ i a, η.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i) :
    (operator X m d).mulVecLin = S.coefficient (m.val+1) (generator X d) ↔
      ∀ i j, η.form (Pi.single i 1)
        (S.coefficient (m.val+1) (generator X d) (Pi.single j 1)) = paired X m d i j := by
  constructor
  · intro h i j
    rw [← h, hmetric, mulVecLin_apply, mulVec_mulVec, operator_eq,
      SemisimpleCalibration.lower_raised, mulVec_single_one, col_apply]
  · intro h
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    apply mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ (accepted X).metric_mul_inverse)
    rw [Pi.basisFun_apply, mulVecLin_apply, mulVec_mulVec, operator_eq,
      SemisimpleCalibration.lower_raised, mulVec_single_one]
    exact funext fun i ↦ (h i j).symm.trans (hmetric i _)

end AxiomaticGW.GKM.IncomingCalibrationOperators

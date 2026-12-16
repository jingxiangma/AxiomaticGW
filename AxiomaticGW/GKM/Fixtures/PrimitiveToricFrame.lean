/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.FirstOrderTFT
public import AxiomaticGW.GKM.Fixtures.SemisimpleCalibration

/-! # The primitive toric basis and its topological metric

The native ordered state basis is lifted to the square-zero ring with one
direction for every primitive curve. Its first-order topological model recovers
the supplied equivariant metric on the flat toric basis. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuartic

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints
open SemisimpleCalibration (presentation request_eq)
open BlowupQuantumIdempotents (Index Direction)
open Matrix

variable (X : SurfaceTarget)

/-- Simultaneous first-order Novikov coefficients at the full primitive curve generators. -/
abbrev PrimitiveScalars := Scalars Coefficient (Direction X)

/-- Canonical rational algebra on the square-zero ring of a rational coefficient field. -/
abbrev scalarAlgebra (K D : Type) [Field K] [Algebra ℚ K] : Algebra ℚ (Scalars K D) :=
  inferInstance

/-- Rational scalars in the native square-zero coefficient ring. -/
scoped instance primitiveScalarAlgebra : Algebra ℚ (PrimitiveScalars X) :=
  scalarAlgebra Coefficient (Direction X)

/-- The toric basis lifted as flat states in classical fixed-point coordinates. -/
def toricBasis : Module.Basis (Index X) (PrimitiveScalars X) (Index X → PrimitiveScalars X) := by
  let f := (algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (m := Index X)
  have h := accepted X
  have hl := congrArg f h.inverse_restrictions
  have hr := congrArg f h.restrictions_inverse
  simp only [map_mul, map_one, h.restrictions_eq] at hl hr
  exact (Pi.basisFun (PrimitiveScalars X) (Index X)).map (Matrix.toLin'OfInv hl hr)

theorem toricBasis_apply (i : Index X) :
    toricBasis X i = flat ((request X).restrictions.col i) := by
  rw [toricBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (request X).restrictions) *ᵥ
    Pi.single i 1 = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- Every native tangent Euler class is invertible in the localized field. -/
theorem euler_ne (i : Index X) : (request X).euler i ≠ 0 := by
  rw [← (accepted X).euler_eq]
  exact (accepted X).euler_ne_zero i

/-- The topological model associated to the three-point import in its flat frame. -/
def model := FirstOrderTFT.theory (request X).euler (presentation X).pairs
  (presentation X).weights (euler_ne X)

theorem model_pair (i j : Index X) :
    (model X).pairing.form (toricBasis X i) (toricBasis X j) =
      algebraMap Coefficient (PrimitiveScalars X) ((tables X).metric i j) := by
  rw [toricBasis_apply, toricBasis_apply, model, FirstOrderTFT.pairing_eq]
  have hm := (presentation X).metric_basis i j
  rw [(presentation X).basis_correct, (presentation X).basis_correct, request_eq] at hm
  have ht : (presentation X).tables = tables X := by cases X <;> rfl
  rw [ht] at hm
  apply TrivSqZeroExt.ext
  · exact hm
  · funext d
    change pairing _ (fun _ ↦ 0) _ + pairing _ _ (fun _ ↦ 0) = 0
    simp only [pairing, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

end AxiomaticGW.GKM.GenusTwoPrimitiveQuartic

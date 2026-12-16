/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGeometry
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMomentReplay

/-! # Matching a supplied cubic coefficient to the native projector archive

The projector rows are fixed by the complete primitive class and the
ordered toric fixed point. Transport to the original basis uses the
restrictions of the labelled insertion. The resulting scalar comparison
does not identify a positive-degree CohFT class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicBinding

open EquivariantCoefficients EquivariantCalibrationReplay RelationCertificate
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicConnection (variation ClassicalPart Equation)
open PrimitiveCubicMoment (predicted)
open PrimitiveCubicMomentReplay (row fraction equivariant)
open GenusTwoClassicalCubicRows (columns cubic)

variable (X : SurfaceTarget) (d : Direction X)
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ)

/-- Recover the predicted insertion in fixed-point coordinates directly
from all the individual localization terms of the native archive. -/
theorem terms (a : Index X → Coefficient) :
    predicted X d ev (PrimitiveCubicLoop.cubic X) a =
      ∑ i, a i * ((row X d i).terms.map fun r ↦ fraction r.2.2).sum := by
  simp only [PrimitiveCubicMoment.candidate, PrimitiveCubicMomentReplay.sum_terms,
    ← PrimitiveCubicMomentReplay.exact_value, PrimitiveCubicLocalization.vanishes,
    mul_zero, Finset.sum_const_zero]

/-- Comparing the marked moments tests every entry of the supplied matrix
once the preceding transport equation and classical part have been checked. -/
theorem archive_iff
    (M : Matrix (Index X) (Index X) Coefficient)
    (hM : M = PrimitiveCubicTransport.cubic X d)
    (h : ev (interpret columns cubic) = 1 / 24) (Y : Mat X)
    (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y) :
    M = variation X d Y ↔ ∀ i, predicted X d ev Y (Pi.single i 1) = equivariant X d i := by
  rw [hM, PrimitiveCubicMoment.projector_iff X d ev Y hY hQ h]
  simp only [PrimitiveCubicMomentReplay.exact_value]

/-- Each signed discrepancy reads off one diagonal entry with its exact Euler factor. -/
theorem discrepancy (h : ev (interpret columns cubic) = 1 / 24) (Y : Mat X)
    (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y) (i : Index X) :
    predicted X d ev Y (Pi.single i 1) - equivariant X d i =
      (request X).euler i * variation X d Y i i / 24 := by
  rw [PrimitiveCubicMoment.residual X d ev Y hY hQ, ← PrimitiveCubicMomentReplay.exact_value,
    PrimitiveCubicLocalization.vanishes, sub_zero]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, PrimitiveCubicResponse.response_eq X ev h]

end AxiomaticGW.GKM.PrimitiveCubicBinding

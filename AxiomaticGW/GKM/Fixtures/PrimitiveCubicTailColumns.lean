/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization

/-! # All two-point columns in the primitive cubic window

At inverse-loop order `k+1` the retained marking carries cotangent power
`k`. First specialize the complete toric column, then identify the ordinary
matrix by the rational-tail recurrence and the genus-zero WDVV reconstruction.
No virtual dimension law is imposed on the localized equivariant states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicTailColumns

open EquivariantCoefficients PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open SmallQuantumGeneratorComparison (state)
open PrimitivePacketTails (calibration coordinates)
open SurfaceDescendant (reconstructedCalibrationMatrix reconstructedCalibrationMatrix_eq)

variable (X : SurfaceTarget) (d : Fin (count X))

/-- The input column is `j` and the output coordinate is `i`. The same
full primitive curve occurs in the packet and the reconstructed matrix. -/
theorem entry (k : ℕ) (j i : Index X) :
    Specializes (calibration X (k+1) (curve X d) (Pi.single j 1) i)
      (reconstructedCalibrationMatrix X (k+1) (curve X d) (state X i) (state X j)) := by
  rw [PrimitivePacketTails.calibration_column]
  exact PrimitiveEllipticAllPowers.column_specializes X (direction X d) k j i

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)

/-- Pass from the ordinary matrix to the attaching state in the same
surface basis as the submitted packet. -/
theorem column
    (hcal : ∀ power beta row col, reconstructedCalibrationMatrix X power beta row col =
      row.coordinate (U.calibrationCoefficient power beta col.value))
    (k : ℕ) (j i : Index X) :
    Specializes (calibration X (k+1) (curve X d) (Pi.single j 1) i)
      (coordinates X (U.calibrationCoefficient (k+1) (curve X d) (state X j).value) i) := by
  rw [PrimitivePacketTails.coordinates_apply, ← hcal]
  exact entry X d k j i

/-- The line and exceptional seeds, WDVV, divisor and rational-tail laws
supply the ordinary matrix identification at every positive order. -/
theorem column_of_wdvv (T : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M I)
    {F : ForgetfulPushforward C I} {A : GWDivisorAxiom Ω F}
    {L : DescendantDivisorLaw M I A} (H : FullDescendantDivisorLaw U L)
    (hpair : T.DivisorPairingCompatible A)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (Fsep : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (J : GluingForgetfulCompatibility Fsep N)
    (hsource : ∀ i, (WDVV.expression i).Compatible Z Fsep N)
    (hboundary : WDVV.BoundaryClassesEqual Fsep)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (P : PsiClasses C)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Z Fsep N)
    {G : StableMapIntersection U} {St : StableMapStabilization G}
    (K : RationalTailIntersection G St P) (k : ℕ) (j i : Index X) :
    Specializes (calibration X (k+1) (curve X d) (Pi.single j 1) i)
      (coordinates X (U.calibrationCoefficient (k+1) (curve X d) (state X j).value) i) :=
  column X d U (reconstructedCalibrationMatrix_eq U T laws H hpair Z Fsep N J
    hsource hboundary p hp P hline hE houtput K) k j i

end AxiomaticGW.GKM.PrimitiveCubicTailColumns

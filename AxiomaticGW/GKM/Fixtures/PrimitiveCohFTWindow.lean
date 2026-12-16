/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatUnit
public import AxiomaticGW.GKM.Fixtures.PrimitiveSmallSplits
public import AxiomaticGW.GKM.Fixtures.SurfaceQuadraticWindow

/-! # Coefficientwise CohFT laws for the quadratic surface packet

All six laws refer to the same tensor, unit and metric. Only the
stable-curve operations are supplied as hypotheses. The conclusion
is restricted to the first positive energy window and dimension two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}

/-- All coefficientwise laws in the common range of the certified quadratic jet.
The same accepted perfect pairing is used for both gluings and for normalization. -/
theorem quadraticTensor_laws (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G)
    (K : HandleGeometry G) :
    CurveClassWindow.Laws (D := X.effective) (E := bound X) (C := C) 2 (accepted X).flatPairing
      (Pi.single (request X).unitIndex 1)
      (fun g S _ _ β hb ↦ quadraticTensor X β hb g (Z g S)) :=
  SurfaceQuadratic.laws X (frame X) (certified_two X) (surfaceMetric_flat X)
    (surfaceUnit_flat X) G H K

end AxiomaticGW.GKM.PrimitiveNovikovWindow

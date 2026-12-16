/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatSewing
public import AxiomaticGW.GKM.SurfaceFlatDimensionTwo

/-! # Separating identities of the primitive packet in dimension two

Both identities use the primitive calibration, the accepted flat form
and the full curve splittings of the surface. Each side is a tensor of
classes in the specified geometric realizations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GiventalNovikovJet (split_bounded)
open GiventalEllipticTwoFrame (handleStable)
open GiventalFivePointLabels (Marks main)
open StableArity (zero_option_fin_two)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))

/-- Gluing a rational tail carrying both old labels onto an unmarked elliptic
component. The input labels of the multilinear map keep the split order. -/
theorem quadraticTensor_ellipticTail
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : GiventalEllipticTailGeometry.Operations G) :
    (∑ s : ↥(X.effective.splittings β), (accepted X).flatPairing.pairContractTarget
      (quadraticTensor X s.val.1 (split_bounded hb s.val s.property).1 1 G.ellipticComponent)
      (quadraticTensor X s.val.2 (split_bounded hb s.val s.property).2 0 G.rationalComponent)) =
    (C.separating 1 0 _ _ handleStable zero_option_fin_two).toLinearMap.compMultilinearMap
      (quadraticTensor X β hb 1 G.ellipticSplit) :=
  (frame X).flatTensor_ellipticTail (certified_two X) (by decide) (accepted X).flatPairing
    (surfaceMetric_flat X) β hb G H

/-- Gluing the two-point tail to the three old marks of a rational component. -/
theorem quadraticTensor_fivePoint
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))} (G : GiventalFivePointGeometry.Geometry Z V U) :
    (∑ s : ↥(X.effective.splittings β), (accepted X).flatPairing.pairContractTarget
      (quadraticTensor X s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (quadraticTensor X s.val.2 (split_bounded hb s.val s.property).2 0 U)) =
    (C.separating 0 0 (Fin 3) (Fin 2) main zero_option_fin_two).toLinearMap.compMultilinearMap
      (quadraticTensor X β hb 0 Z) :=
  (frame X).flatTensor_fivePoint (certified_two X) (by decide) (accepted X).flatPairing
    (surfaceMetric_flat X) β hb G

end AxiomaticGW.GKM.PrimitiveNovikovWindow

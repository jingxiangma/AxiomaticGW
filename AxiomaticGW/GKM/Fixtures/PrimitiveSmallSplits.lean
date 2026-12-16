/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveDimensionTwoSewing
public import AxiomaticGW.GKM.SurfaceFlatSmallSplits

/-! # Separating gluing throughout the primitive dimension-two range

The same primitive packet is used for both components, in the state
basis and the curve monoid of the accepted surface.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GiventalNovikovJet (split_bounded)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    {l r : ℕ} {S U : Type} [Fintype S] [Fintype U]

/-- Every stable separating pullback through dimension two is a convolution
over the effective classes, with the accepted inverse pairing at the node. -/
theorem quadraticTensor_separating_of_dimension_le_two
    {Z : ∀ g S, [Fintype S] → StrataRealization C g S} (G : GiventalSmallSplits.Geometry Z)
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2) :
    (∑ q : ↥(X.effective.splittings β), (accepted X).flatPairing.pairContractTarget
      (quadraticTensor X q.val.1 (split_bounded hb q.val q.property).1 l (Z l (Option S)))
      (quadraticTensor X q.val.2 (split_bounded hb q.val q.property).2 r (Z r (Option U)))) =
    (C.separating l r S U s t).toLinearMap.compMultilinearMap
      (quadraticTensor X β hb (l + r) (Z (l + r) (S ⊕ U))) :=
  (frame X).flatTensor_separating_of_dimension_le_two (certified_two X) (by decide)
    (accepted X).flatPairing (surfaceMetric_flat X) β hb G s t hd

end AxiomaticGW.GKM.PrimitiveNovikovWindow

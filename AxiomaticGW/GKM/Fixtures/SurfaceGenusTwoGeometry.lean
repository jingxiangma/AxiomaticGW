/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveUnitGeometry
public import AxiomaticGW.GKM.Fixtures.GiventalGenusTwoHandleCutVolumes
public import AxiomaticGW.GKM.GiventalGenusTwoHodge

/-! # Geometric inputs for both unmarked genus-two boundaries

Use the same elliptic classes, forgetful maps and volume normalization as
the dimension-two packet. The extra data refer to gluing, tautological
classes and pairing detection, independently of the submitted loop.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients GiventalGenusTwoHandleMoments
open GiventalGenusTwoBoundary (Picard Relations)
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoSeparating (TensorDual)

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V} (G : GiventalSmallSplits.Geometry Z)

local notation "M" => Z 2 (Fin 0)
local notation "S" => Option (Option (Fin 0))
local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => GiventalGenusTwoHandle.flagsStable (Fin 0)

/-- The additional geometric hypotheses for the two ordered genus-two
normalizations. Both use the same Hodge class and smooth realizations. -/
structure GenusTwoGeometry where
  /-- Transport from the empty set to the disjoint union of two empty sets. -/
  relabel : (M).RelabelCompatible (Z 2 (Fin 0 ⊕ Fin 0)) s (handleStable.separating handleStable)
    (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0).symm
  /-- The ambient fundamental class is the cohomological identity. -/
  fundamental : (M).map (StrataModule.basis GiventalGenusTwoBoundary.unit) = 1
  /-- Realizations on the one- and two-marked universal curves. -/
  ops : Operations G.elliptic.forget G.elliptic.psi M
  /-- Geometric vanishing of the seven submitted rows in codimension two. -/
  relations : Relations M
  /-- Gluing the ordered handle and forgetting an extra mark commute. -/
  loopForget : ForgetfulNonseparatingComposition G.elliptic.forget G.elliptic.irr
  /-- The analogous compatibility for a separating node. -/
  splitForget : ForgetfulSeparatingComposition G.elliptic.forget G.elliptic.sep
  /-- Detection by the intersection pairing on the ordered handle normalization. -/
  handleDual : Function.Injective (fun y : C.H 1 S ↦
    fun z ↦ G.elliptic.integration.integrate 1 _ t (y * z))
  /-- Detection on the two elliptic components. -/
  splitDual : TensorDual G.elliptic.integration
  /-- Geometric Picard row and Mumford identity. -/
  picard : Picard M
  /-- The same Chern polynomial supplies both Hodge restrictions. -/
  chern : HodgeCohFT.HodgeChernPolynomial C
  /-- Normalization of the Hodge class on the one-pointed elliptic curve. -/
  ellipticHodge : (chern.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
    G.elliptic.psi.psi 1 _ GenusOnePsi.stableArity 0
  /-- Identify the Picard class with the first Chern class of this polynomial. -/
  ambientHodge : picard.hodge = (chern.total 2 _ s).coeff 1

variable {G} (J : GenusTwoGeometry G) (H : UnitGeometry G)

/-- The known elliptic volume laws and compatibility with the handle
pushforward give all universal-curve inputs used by both cuts. -/
def GenusTwoGeometry.laws (J : GenusTwoGeometry G) (H : UnitGeometry G) :
    Geometry G.elliptic.forget G.elliptic.sep G.elliptic.irr G.elliptic.psi := by
  let L := H.ellipticVolumes
  refine ⟨L.K, L.hK, L.T, L.Q, L.G, J.loopForget, ?_, ?_, L.vol⟩
  · simpa only [EllipticPairVolumes.ellipticBoundary, div_eq_mul_inv, map_mul, map_one,
      map_inv₀, map_ofNat] using L.hp
  · simpa only [PsiClasses.kappa, zero_add, pow_one] using L.laws.new

/-- The separating Hodge restriction follows by multiplicativity. -/
def GenusTwoGeometry.separating (J : GenusTwoGeometry G) (H : UnitGeometry G) :
    GiventalGenusTwoSeparating.Geometry G.elliptic.forget G.elliptic.sep G.elliptic.irr
      G.elliptic.psi M :=
  ⟨J.laws H, J.ops, J.splitForget, J.splitDual, J.picard,
    (GiventalGenusTwoHodge.restrictions J.chern (J.laws H) J.ellipticHodge J.picard
      J.ambientHodge).1⟩

include H in
/-- The same Hodge class restricts to the elliptic line at the handle. -/
theorem GenusTwoGeometry.handleHodge :
    C.nonseparating 1 _ s J.picard.hodge = line G.elliptic.irr :=
  (GiventalGenusTwoHodge.restrictions J.chern (J.laws H) J.ellipticHodge J.picard
    J.ambientHodge).2

end AxiomaticGW.GKM.PrimitiveNovikovWindow

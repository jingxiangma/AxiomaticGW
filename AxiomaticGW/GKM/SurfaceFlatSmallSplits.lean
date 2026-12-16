/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceFlatDimensionTwo
public import AxiomaticGW.GKM.SurfaceSmallSplits

/-! # Separating gluing on arbitrary marked sets through dimension two

The pairing in the supplied basis is constant. Both tensors at the node
are evaluated at their own effective curve classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients GiventalNovikovGraphAction
open GiventalNovikovJet (split_bounded)

variable {B ι : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T : ℕ → ι → NovikovSeries D Coefficient}
    {S U : Type} [Fintype S] [Fintype U]
    {C : StableCurveCohomology Coefficient}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T) (hn : 1 ≤ n)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)

include hn hη in
/-- The separating law of the curve-class indexed tensor on the full window
through dimension two. Both contraction orders and all label sets are allowed. -/
theorem flatTensor_separating_of_dimension_le_two
    {Z : ∀ g S, [Fintype S] → StrataRealization C g S} (G : GiventalSmallSplits.Geometry Z)
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2) :
    (∑ q : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c q.val.1 (split_bounded hb q.val q.property).1 l (Z l (Option S)))
      (frame.flatTensor c q.val.2 (split_bounded hb q.val q.property).2 r (Z r (Option U)))) =
    (C.separating l r S U s t).toLinearMap.compMultilinearMap
      (frame.flatTensor c β hb (l + r) (Z (l + r) (S ⊕ U))) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_separating_cut c π hη β hb, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, flatTensor_apply, surfaceClass,
    separating_of_dimension_le_two c hn β hb G s t hd]
  rfl

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

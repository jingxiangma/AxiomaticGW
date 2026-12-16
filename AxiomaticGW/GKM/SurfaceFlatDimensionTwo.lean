/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceEllipticTailSewing
public import AxiomaticGW.GKM.SurfaceFivePointSewing
public import AxiomaticGW.GKM.SurfaceFlatFourPoint

/-! # Flat separating identities in dimension two

The inverse form contracts two independent curve coefficients. The
comparison holds on the full product of the class spaces, so it retains
the divisors on the positive-dimensional component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients GiventalNovikovGraphAction
open GiventalNovikovJet (split_bounded)
open GiventalEllipticTwoFrame (handleStable)
open GiventalFivePointLabels (Marks main)
open StableArity (zero_option_fin_two)

variable {B ι : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T) (hn : 1 ≤ n)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)

include hη hn

/-- Gluing a rational tail carrying both old labels onto an unmarked elliptic
component. The input labels of the multilinear map keep the split order. -/
theorem flatTensor_ellipticTail
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : GiventalEllipticTailGeometry.Operations G) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 1 G.ellipticComponent)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 0 G.rationalComponent)) =
    (C.separating 1 0 _ _ handleStable zero_option_fin_two).toLinearMap.compMultilinearMap
      (frame.flatTensor c β hb 1 G.ellipticSplit) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_separating_cut c π hη β hb, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, flatTensor_apply, surfaceClass, ellipticTail_separating c hn β hb G H]
  rfl

/-- Gluing the two-point tail to the three old marks of a rational component. -/
theorem flatTensor_fivePoint
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))} (G : GiventalFivePointGeometry.Geometry Z V U) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 0 U)) =
    (C.separating 0 0 (Fin 3) (Fin 2) main zero_option_fin_two).toLinearMap.compMultilinearMap
      (frame.flatTensor c β hb 0 Z) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_separating_cut c π hη β hb, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, flatTensor_apply, surfaceClass, fivePoint_separating c hn β hb G]
  rfl

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

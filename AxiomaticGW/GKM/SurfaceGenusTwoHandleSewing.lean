/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleSewing
public import AxiomaticGW.GKM.SurfaceFlatHandle

/-! # Unmarked genus-two handle in the submitted flat basis

The two flag insertions are contracted by the inverse flat metric.
In moving coordinates the same contraction is diagonal.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix EquivariantCoefficients GiventalGenusTwoBoundary
open GiventalGenusTwoHandleMoments
open GiventalGenusTwoHandleCut (Volumes labels)
open StrataModule (basis)

variable {B ι : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)

local notation "S" => Option (Option (Fin 0))
local notation "t" => GiventalGenusTwoHandle.flagsStable (Fin 0)
local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)

include hη in
/-- The nonseparating gluing axiom on the unmarked genus-two space, for
each retained curve and the original jet in the submitted flat basis. -/
theorem flatTensor_nonseparating_genusTwo (hn : 2 ≤ n)
    {W : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry W V)
    (A : Geometry G.forget G.sep G.irr G.psi)
    {Z : StrataRealization C 2 (Fin 0)} (O : Operations G.forget G.psi Z)
    (hz : Relations Z) (hfund : Z.map (basis GiventalGenusTwoBoundary.unit) = 1)
    (dual : Function.Injective (fun y : C.H 1 S ↦ fun z ↦ G.integration.integrate 1 _ t (y * z)))
    (pic : Picard Z) (hL : C.nonseparating 1 _ s pic.hodge = line G.irr)
    (Y : StrataRealization C 1 S)
    (hr : W.RelabelCompatible Y GiventalEllipticTwoFrame.stable t labels)
    (vol : Volumes W G.integration)
    (detect : ∀ z ∈ (C.H 1 S).degree 2, G.integration.integrate 1 S t z = 0 → z = 0) :
    π.selfContractTarget ((frame.flatTensor c β hb 1 Y).domDomCongr (doubleOptionEquiv (Fin 0))) =
      (C.nonseparating 1 _ s).toLinearMap.compMultilinearMap (frame.flatTensor c β hb 2 Z) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_selfContract c π hη, LinearMap.compMultilinearMap_apply, flatTensor_apply]
  exact (handle_sewing c hn β hb G A O hz hfund dual pic hL Y hr vol detect
    (fun j ↦ P *ᵥ fun k ↦ NovikovSeries.C D (a j k))).symm

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

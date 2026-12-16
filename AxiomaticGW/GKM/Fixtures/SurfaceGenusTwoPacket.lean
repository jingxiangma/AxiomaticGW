/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassGenusTwoSewing
public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoGeometry
public import AxiomaticGW.GKM.SurfaceGenusTwoHandleSewing
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingSewing

/-! # The two genus-two gluing laws for a single GKM packet

Use the same family of stable-curve realizations as the dimension-two
window. The proof evaluates neither the surface states nor the curve
variables at numerical values.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients PrimitiveNovikovWindow
open GiventalGenusTwoHandleCut (labels volumes_of_geometry)
open GiventalGenusTwoHandle (flagsStable)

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
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}

include hη in
/-- Both restrictions of the submitted unmarked tensor, uniformly in the
retained full curve class. Order two suffices after restriction to the
boundary. The ambient space itself has dimension three. -/
theorem flatTensor_genusTwoSewing (hn : 2 ≤ n)
    (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G) (J : GenusTwoGeometry G) :
    CurveClassWindow.GenusTwoSewing (D := D) (E := E) (C := C) π
      (fun l V _ _ β hb ↦ frame.flatTensor c β hb l (Z l V)) where
  nonseparating β hb :=
    frame.flatTensor_nonseparating_genusTwo c π hη β hb hn G.elliptic (J.laws H) J.ops
      J.relations J.fundamental J.handleDual J.picard (J.handleHodge H) _
      (G.relabel _ _ labels (by decide))
      (volumes_of_geometry G.elliptic H.ellipticVolumes H.ellipticTop)
      (detect_relabel (flagsStable _) labels H.ellipticDetect)
  separating β hb := by
    rw [← G.left]
    exact frame.flatTensor_separating_genusTwo_of_operations c π hη β hb hn G.elliptic
      G.operations (J.separating H) J.relations J.fundamental _ J.relabel

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

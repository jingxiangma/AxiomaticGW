/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatUnit
public import AxiomaticGW.GKM.SurfaceFlatHandle
public import AxiomaticGW.GKM.SurfaceFlatPairing
public import AxiomaticGW.GKM.SurfaceFlatSmallSplits
public import AxiomaticGW.GKM.SurfaceFlatUnit

/-! # Coefficientwise CohFT laws for a quadratic surface packet

At any energy bound a certified moving frame with constant surface metric
and unit satisfies the six laws through dimension two under the stated
geometric operations. The separating contraction includes every effective
splitting. Unit insertion follows from the graph action and top detection.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients GiventalEllipticDivisorShapes GiventalEllipticSelfPullback

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}

/-- Realize the handle divisors using the same elliptic operations and
family of stratum maps as for the separating cut and the unit. -/
structure HandleGeometry (G : GiventalSmallSplits.Geometry Z) where
  /-- Divisors on the curve before cutting, with one or two old marks. -/
  divisor : ∀ {S : Type} [Fintype S] (s : StableArity 1 S), Fintype.card S ≤ 2 →
    HandleDivisorRealization G.elliptic.forget G.elliptic.sep G.elliptic.irr G.elliptic.psi Z s
  /-- Realization on the ordered rational normalization in one labelling. -/
  cut : ∀ {S : Type} [Fintype S] [DecidableEq S] (s : StableArity 1 S), Fintype.card S ≤ 2 →
    ∃ (n : ℕ) (e : Old n ≃ S), GiventalEllipticHandleLower.Geometry
      G.elliptic.forget G.elliptic.sep G.elliptic.irr G.elliptic.psi Z s n e

end AxiomaticGW.GKM.PrimitiveNovikovWindow

namespace AxiomaticGW.GKM.SurfaceQuadratic

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open PrimitiveNovikovWindow (HandleGeometry UnitGeometry)

variable (X : SurfaceTarget) {E : ℕ}
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Index X))
      (accepted X).flatPairing.form).map (NovikovSeries.C X.effective))
    (hu : u = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i))
    {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}

include hη hu

/-- A certified frame and quadratic jet give all six bounded CohFT laws
with the accepted pairing and unit under the stable-curve realization laws. -/
theorem laws (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G) (K : HandleGeometry G) :
    CurveClassWindow.Laws (D := X.effective) (E := E) (C := C) 2 (accepted X).flatPairing
      (Pi.single (request X).unitIndex 1)
      (fun l S _ _ β hb ↦ f.flatTensor jet β hb l (Z l S)) where
  relabel l S U _ _ s t e β hb hd :=
    f.flatTensor_relabel jet β hb (Z l S) (Z l U) s t e (G.relabel s t e hd)
  unit_insert _ _ _ s β hb hd a := unit_insert X f jet hu β hb G H s hd a
  nonseparating l S _ s β hb hd := by
    classical
    simp only [StableArity.dimension] at hd
    have hl : l = 0 := by omega
    subst l
    have hs : Fintype.card S ≤ 2 := by omega
    obtain ⟨n, e, geom⟩ := K.cut s hs
    exact f.flatTensor_nonseparating_of_card_le_two jet (accepted X).flatPairing hη β hb
      G.elliptic.forget G.elliptic.sep G.elliptic.irr G.elliptic.psi Z s (K.divisor s hs)
      n e geom (by decide) hs
  separating l r S U _ _ s t β hb hd :=
    f.flatTensor_separating_of_dimension_le_two jet (by decide) (accepted X).flatPairing
      hη β hb G s t hd
  normalization_zero a :=
    f.flatTensor_normalization_zero jet (accepted X).flatPairing hη _ hu _ _ G.five.rational_one a
  normalization_nonzero β hb hne a :=
    f.flatTensor_normalization_nonzero jet (accepted X).flatPairing hη _ hu β hb hne _
      G.five.rational_one a

end AxiomaticGW.GKM.SurfaceQuadratic

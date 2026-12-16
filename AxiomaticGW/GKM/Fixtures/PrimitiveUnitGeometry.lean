/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticFlatUnit
public import AxiomaticGW.GKM.GiventalFivePointTopIntegralVolumes
public import AxiomaticGW.GKM.SurfaceSmallSplitGeometry

/-! # Geometric hypotheses for the flat unit through dimension two

These are laws of the stable-curve realization. They contain neither a
unit equation for the submitted tensor nor a vanishing assumption on
its graph action. Top-degree detection is needed at just two arities.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients GiventalDivisorUnit

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}

/-- Forgetful and intersection data for the same realizations used in sewing. -/
structure UnitGeometry (G : GiventalSmallSplits.Geometry Z) where
  /-- The divisor action is realized compatibly with forgetting in genus zero. -/
  rationalFirst : FirstOrderUnitRealization G.five.forget G.five.sep G.five.irr G.five.psi Z 0
  /-- The analogous compatibility on the elliptic component. -/
  ellipticFirst : FirstOrderUnitRealization G.elliptic.forget G.elliptic.sep G.elliptic.irr
    G.elliptic.psi Z 1
  /-- Normalization of the fundamental class on the rational tripod. -/
  rationalVolume :
    G.five.integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1
  /-- Smooth five-point decorations agree with the geometric operations. -/
  rationalTop : GiventalFivePointVolumes.Operations G.five.forget G.five.psi
    GiventalFivePointTopFrame.stable (Z 0 (Fin 5))
  /-- Intersection laws on the twice-marked elliptic curve. -/
  ellipticVolumes : EllipticPairVolumes.Geometry G.elliptic.forget G.elliptic.sep
    G.elliptic.irr G.elliptic.psi
  /-- Realizations of the twice-marked elliptic decorations. -/
  ellipticTop : EllipticPairTopVolumes.Operations G.elliptic
  /-- Integration detects degree two on the rational five-point space. -/
  rationalDetect : ∀ x ∈ (C.H 0 (Fin 5)).degree 2,
    G.five.integration.integrate 0 _ GiventalFivePointTopFrame.stable x = 0 → x = 0
  /-- Integration detects degree two on the elliptic two-point space. -/
  ellipticDetect : ∀ x ∈ (C.H 1 (Fin 2)).degree 2,
    G.elliptic.integration.integrate 1 _ GiventalEllipticTwoFrame.stable x = 0 → x = 0

/-- Detection in one labelling suffices for every equivalent set of marks. -/
theorem detect_relabel {g : ℕ} {V W : Type} [Fintype V] [Fintype W]
    {I : StableCurveIntegration C} {s : StableArity g V} (t : StableArity g W) (e : V ≃ W)
    (detect : ∀ x ∈ (C.H g V).degree 2, I.integrate g _ s x = 0 → x = 0) :
    ∀ x ∈ (C.H g W).degree 2, I.integrate g _ t x = 0 → x = 0 := by
  intro x hx h
  apply (C.rename g _ _ t s e.symm).injective
  rw [map_zero]
  apply detect _ (C.rename_degree g _ _ t s e.symm 2 x hx)
  rw [I.integrate_rename, h]

end AxiomaticGW.GKM.PrimitiveNovikovWindow

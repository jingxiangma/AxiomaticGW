/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveRationalFlatUnit
public import AxiomaticGW.GKM.Fixtures.PrimitiveUnitGeometry

/-! # The quadratic unit through dimension two

Stability leaves three cases for the curve before adding the marking.
Each rational case and the elliptic case use the flat unit at the index
specified by the surface request.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)

namespace SurfaceQuadratic

open PrimitiveNovikovWindow (UnitGeometry detect_relabel)

variable (X : SurfaceTarget) {E : ℕ}
    {m v u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {τ : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E m P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 m v R τ)
    (hunit : u = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i))
    {C : StableCurveCohomology Coefficient}
    {g : ℕ} {S : Type} [Fintype S] {Z : ∀ g V, [Fintype V] → StrataRealization C g V}

include hunit in
/-- The unit pulls back the original tensor through stable dimension two,
including coefficients with decomposable positive curve class. -/
theorem unit_insert
    (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G)
    (s : StableArity g S) (hd : StableArity.dimension g (Option S) ≤ 2)
    (a : S → Index X → Coefficient) :
    f.flatTensor jet β hb g (Z g (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget g S s (f.flatTensor jet β hb g (Z g S) a) := by
  have cases : (g = 0 ∧ Fintype.card S = 3) ∨ (g = 0 ∧ Fintype.card S = 4) ∨
      (g = 1 ∧ Fintype.card S = 1) := by
    simp only [StableArity, StableArity.dimension, Fintype.card_option] at s hd
    omega
  rcases cases with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · exact f.flatTensor_unit_insert_of_dimension_le_one jet _
      hunit β hb G.five.forget G.five.sep G.five.irr G.five.psi Z
      H.rationalFirst (by decide) s (by
        simp only [StableArity.dimension, Fintype.card_option, hc]
        decide) a
  · let e := (finSuccEquiv 4).trans (Fintype.equivFinOfCardEq hc).symm.optionCongr
    exact fivePoint_unit X f jet hunit β hb G.five H.rationalVolume
      (fun σ ↦ G.relabel _ _ σ (by decide)) H.rationalTop H.rationalFirst s e rfl
      (G.relabel _ _ e (by decide)) (detect_relabel s.option e H.rationalDetect) a
  · let e := (finSuccEquiv 1).trans (Fintype.equivFinOfCardEq hc).symm.optionCongr
    exact elliptic_unit X f jet hunit β hb G.elliptic H.ellipticVolumes H.ellipticTop
      H.ellipticFirst s e rfl (G.relabel _ _ e (by decide))
      (detect_relabel s.option e H.ellipticDetect) a

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {g : ℕ} {S : Type} [Fintype S] {Z : ∀ g V, [Fintype V] → StrataRealization C g V}

/-- In the first positive Novikov window the order-two tensor satisfies the
full unit insertion law whenever the space with the extra mark has dimension
at most two. All remaining geometric hypotheses concern the realization. -/
theorem quadraticTensor_unit_of_dimension_le_two
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G)
    (s : StableArity g S) (hd : StableArity.dimension g (Option S) ≤ 2)
    (a : S → Index X → Coefficient) :
    quadraticTensor X β hb g (Z g (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget g S s (quadraticTensor X β hb g (Z g S) a) :=
  SurfaceQuadratic.unit_insert X (frame X) (certified_two X) (surfaceUnit_flat X) β hb G H s hd a

end PrimitiveNovikovWindow
end AxiomaticGW.GKM

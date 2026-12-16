/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindow
public import AxiomaticGW.GKM.GiventalGenusTwoHandle
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # The two unmarked genus-two sewing laws in a curve-class window

This is the part of the dimension-three axioms whose normalizations
are the marked elliptic curves used at dimension two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.CurveClassWindow

open GiventalNovikovJet (split_bounded)
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoHandle (stable flagsStable)

variable {R V B : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}
    {E : ℕ}

local notation "U" => Fin 0
local notation "e" => handleStable

/-- Both ordered gluing laws at the canonical empty label sets. -/
structure GenusTwoSewing (pairing : SymmetricPerfectPairing R V)
    (omega : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      (β : B) → β ∈ D.bounded E → MultilinearMap R (fun _ : S ↦ V) (C.H g S)) : Prop where
  /-- Nonseparating gluing at fixed curve class. -/
  nonseparating : ∀ (β : B) (hb : β ∈ D.bounded E),
    pairing.selfContractTarget
        ((omega 1 (Option (Option U)) (flagsStable U) β hb).domDomCongr (doubleOptionEquiv U)) =
      (C.nonseparating 1 U (stable U)).toLinearMap.compMultilinearMap (omega 2 U (stable U) β hb)
  /-- Separating gluing over all retained splittings. -/
  separating : ∀ (β : B) (hb : β ∈ D.bounded E),
    (∑ q : ↥(D.splittings β), pairing.pairContractTarget
        (omega 1 (Option U) e q.val.1 (split_bounded hb q.val q.property).1)
        (omega 1 (Option U) e q.val.2 (split_bounded hb q.val q.property).2)) =
      (C.separating 1 1 U U e e).toLinearMap.compMultilinearMap
        (omega 2 (U ⊕ U) (handleStable.separating e) β hb)

/-- A dimension-three window supplies exactly these two restrictions. -/
theorem Laws.genusTwoSewing {pairing : SymmetricPerfectPairing R V} {unit : V}
    {omega : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      (β : B) → β ∈ D.bounded E → MultilinearMap R (fun _ : S ↦ V) (C.H g S)}
    (H : Laws (D := D) (E := E) (C := C) 3 pairing unit omega) :
    GenusTwoSewing (D := D) (E := E) (C := C) pairing omega where
  nonseparating β hb := H.nonseparating 1 U (stable U) β hb (by decide)
  separating β hb := H.separating 1 1 U U e e β hb (by decide)

end AxiomaticGW.GKM.CurveClassWindow

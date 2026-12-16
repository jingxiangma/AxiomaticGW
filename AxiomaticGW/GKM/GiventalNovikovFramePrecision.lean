/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Identifying an imported moving frame from its retained coefficients

Every effective splitting in a finite energy window stays in that window.
Consequently the two inverse equations, the flat unit and the pullback metric
transfer from a known frame to its submitted tables at that precision.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNovikovFrame

open GiventalNovikovJet GiventalNovikovEdge

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E : ℕ}
    {g g' u u' : ι → NovikovSeries D K}
    {P P' Q Q' eta eta' : Matrix ι ι (NovikovSeries D K)}

/-- Agreement on the retained coefficients of the two frame matrices, the unit
and both metrics suffices even for curve splittings with a zero-class factor. -/
theorem Certified.of_agree (f : Certified D E g P Q eta u)
    (hg : ∀ i b, b ∈ D.bounded E → g' i b = g i b)
    (hP : ∀ i j b, b ∈ D.bounded E → P' i j b = P i j b)
    (hQ : ∀ i j b, b ∈ D.bounded E → Q' i j b = Q i j b)
    (heta : ∀ i j b, b ∈ D.bounded E → eta' i j b = eta i j b)
    (hu : ∀ i b, b ∈ D.bounded E → u' i b = u i b) : Certified D E g' P' Q' eta' u' := by
  have mul {a a' v v' : NovikovSeries D K}
      (ha : ∀ b ∈ D.bounded E, a' b = a b) (hv : ∀ b ∈ D.bounded E, v' b = v b)
      (b : B) (hb : b ∈ D.bounded E) :
      productCoeff D a' v' b = productCoeff D a v b := by
    have pa := (quotient_eq_iff D E a' a).mpr ha
    have pv := (quotient_eq_iff D E v' v).mpr hv
    exact (quotient_eq_iff D E (a' * v') (a * v)).mp (by rw [map_mul, map_mul, pa, pv]) b hb
  constructor
  · intro b hb i j
    rw [← f.forwardInverse b hb i j]
    exact Finset.sum_congr rfl (fun k _ ↦ mul (hP i k) (hQ k j) b hb)
  · intro b hb i j
    rw [← f.inverseForward b hb i j]
    exact Finset.sum_congr rfl (fun k _ ↦ mul (hQ i k) (hP k j) b hb)
  · intro b hb i
    rw [← f.unit b hb i]
    exact Finset.sum_congr rfl (fun j _ ↦ mul (hP i j) (hu j) b hb)
  · intro b hb i j
    rw [heta i j b hb, ← f.metric b hb i j]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨h₁, h₂⟩ := split_bounded hb s hs
    rw [mul (hP k i) (hg k) s.1 h₁, hP k j s.2 h₂]

end AxiomaticGW.GKM.GiventalNovikovFrame

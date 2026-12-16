/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindow

/-! # Transport of bounded curve-class laws

The normalization and both branches of each sewing identity lie within
the same dimension bound as the ambient class. Agreement outside the
retained range is unnecessary.
-/

public section

namespace AxiomaticGW.GKM.CurveClassWindow

variable {R V B : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}
    {E n : ℕ} {pairing : SymmetricPerfectPairing R V} {unit : V}

/-- Transfer all six laws from a class family agreeing on the retained
curve coefficients at stable arities of dimension at most `n`. -/
theorem Laws.congr
    {ω ω' : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      (β : B) → β ∈ D.bounded E → MultilinearMap R (fun _ : S ↦ V) (C.H g S)}
    (h : Laws n pairing unit ω)
    (he : ∀ (g : ℕ) (S : Type) [Fintype S] (s : StableArity g S)
      (β : B) (hb : β ∈ D.bounded E), StableArity.dimension g S ≤ n →
        ω g S s β hb = ω' g S s β hb) :
    Laws n pairing unit ω' where
  relabel g S T _ _ s t e β hb hd := by
    have ht : StableArity.dimension g T ≤ n := (StableArity.dimension_equiv e).symm.trans_le hd
    rw [← he g S s β hb hd, ← he g T t β hb ht]
    exact h.relabel g S T s t e β hb hd
  unit_insert g S _ s β hb hd a := by
    have hs := (StableArity.dimension_option s).symm.trans_le hd
    rw [← he g _ s.option β hb hd, ← he g S s β hb (by omega)]
    exact h.unit_insert g S s β hb hd a
  nonseparating g S _ s β hb hd := by
    have hs := (StableArity.dimension_nonseparating s).trans_le hd
    rw [← he _ S s β hb hd, ← he g _ (StableArity.double_option_iff.mpr s) β hb (by omega)]
    exact h.nonseparating g S s β hb hd
  separating l r S T _ _ s t β hb hd := by
    have hs := (StableArity.dimension_separating s t).trans_le hd
    rw [← he _ _ (s.separating t) β hb hd, ← h.separating l r S T s t β hb hd]
    refine Finset.sum_congr rfl fun split _ ↦ ?_
    rw [← he l _ s _ _ (by omega), ← he r _ t _ _ (by omega)]
  normalization_zero a := by
    rw [← he _ _ StableArity.zero_option_fin_two _ _ (Nat.zero_le n)]
    exact h.normalization_zero a
  normalization_nonzero β hb hβ a := by
    rw [← he _ _ StableArity.zero_option_fin_two β hb (Nat.zero_le n)]
    exact h.normalization_nonzero β hb hβ a

end AxiomaticGW.GKM.CurveClassWindow

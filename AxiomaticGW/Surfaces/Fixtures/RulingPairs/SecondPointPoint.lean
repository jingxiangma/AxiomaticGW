/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch000
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch040
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch080
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch120
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch160
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch200
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftBatch240
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShiftSeeds

/-! # Cancellation of the shifted H equation on E₂ + L

The second ruling uses the canonical shift E₁, so its shifted class is H.
The lower-genus part is 1/288 and the three class-zero divisor coefficients
are 3, 1, 0. The signed seed contribution cancels that lower-genus part.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H

namespace SecondShift
open BlowupTwoShiftedPointSources

/-- The full list of original marked contractions before reinstating the relation weights. -/
theorem representatives_checked (k : Fin 280) :
    contraction (L24Gluing.term (representative k)) (shifted 1) backend = table k.val := by
  have all : ∀ j : Fin 280, checkedAt (0 + j.val) := by
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 0)
      (size := 20) (tail := 260) checked0
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 20)
      (size := 20) (tail := 240) checked20
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 40)
      (size := 20) (tail := 220) checked40
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 60)
      (size := 20) (tail := 200) checked60
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 80)
      (size := 20) (tail := 180) checked80
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 100)
      (size := 20) (tail := 160) checked100
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 120)
      (size := 20) (tail := 140) checked120
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 140)
      (size := 20) (tail := 120) checked140
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 160)
      (size := 20) (tail := 100) checked160
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 180)
      (size := 20) (tail := 80) checked180
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 200)
      (size := 20) (tail := 60) checked200
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 220)
      (size := 20) (tail := 40) checked220
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := checkedAt) (start := 240)
      (size := 20) (tail := 20) checked240
    exact checked260
  have hk : Fin.ofNat 280 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simpa only [checkedAt, Nat.zero_add, hk] using all k

/-- The full weighted lower-genus constant in the original shifted equation. -/
theorem constant_value : SurfaceGenusTwoBlowupScalar.constant 0 (state 1) = 1 / 288 :=
  (constant_eq backend table representatives_checked).trans signed_table

end SecondShift

/-- The original hyperplane pivot vanishes by cancellation with the class-zero seeds. -/
theorem second_ruling_hyperplane_zero :
    SurfaceGenusTwoBlowupRecursion.values 0 (state 1) = 0 := by
  obtain ⟨hh, h₁, h₂⟩ := second_seed_coefficients
  rw [value_eq, SecondShift.constant_value, hh, h₁, h₂]
  norm_num

end AxiomaticGW.BlowupTwoRuling.H

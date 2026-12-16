/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Agreements
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Constants
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch01
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch02
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch03
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch04
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch05
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch06
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch07
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch08
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch09
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch10
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch11
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch12
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch13
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Batch14

/-! # Vanishing of the full lower-genus constants at E₁+2L and 2E₁+L -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

/-- Both shifted lower-genus sums vanish at every individual representative. -/
theorem representatives_zero (k : Fin 280) : terms (representative k) = (0, 0) := by
  have all : ∀ j : Fin 280, vanishesAt (0 + j.val) := by
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 0)
      (size := 20) (tail := 260) vanishes0
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 20)
      (size := 20) (tail := 240) vanishes20
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 40)
      (size := 20) (tail := 220) vanishes40
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 60)
      (size := 20) (tail := 200) vanishes60
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 80)
      (size := 20) (tail := 180) vanishes80
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 100)
      (size := 20) (tail := 160) vanishes100
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 120)
      (size := 20) (tail := 140) vanishes120
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 140)
      (size := 20) (tail := 120) vanishes140
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 160)
      (size := 20) (tail := 100) vanishes160
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 180)
      (size := 20) (tail := 80) vanishes180
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 200)
      (size := 20) (tail := 60) vanishes200
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 220)
      (size := 20) (tail := 40) vanishes220
    apply BlowupTwoDoubleLinePairComponents.followedBy (P := vanishesAt) (start := 240)
      (size := 20) (tail := 20) vanishes240
    exact vanishes260
  have hk : Fin.ofNat 280 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simpa only [vanishesAt, Nat.zero_add, hk] using all k

/-- Original complete signed lower-genus sums for the two shifted hyperplane equations. -/
theorem constants_zero :
    (∑ k ∈ BlowupTwoDoubleLineBP.ShiftedLower.remaining,
      BlowupTwoDoubleLineBP.ShiftedLower.weighted k) = 0 ∧
      SurfaceGenusTwoBlowupScalar.constant 0 (BlowupTwoRuling.H.state 0) = 0 := by
  have hz := all_terms_zero agreement representatives_zero
  constructor
  · apply Finset.sum_eq_zero
    intro k _
    exact (BlowupTwoDoubleLineBP.ShiftedLower.dimensionWeighted_eq k).symm.trans
      (congrArg Prod.fst (hz k))
  · rw [BlowupTwoRuling.H.constant_eq_sum (BlowupTwoRuling.Third.backend 0) 0]
    apply Finset.sum_eq_zero
    intro k _
    exact (BlowupTwoRuling.H.dimensionWeighted_orthogonal 0 k).symm.trans
      (congrArg Prod.snd (hz k))

end AxiomaticGW.BlowupTwoShiftedPointSources

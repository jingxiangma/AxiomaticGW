/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondShift

/-! # Unweighted L24 contractions for the shifted class H

The representative table has fourteen blocks of twenty. Its entries are
verified against the original marked contractions in the source batches.
The final sum uses all the original signed relation weights.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H.SecondShift
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache SurfacePointBenchmarkCache
open BlowupTwoShiftedPointSources

set_option Elab.async false
set_option maxRecDepth 65536

/-- Candidate values in the original order of the 280 marked representatives. -/
def table (n : ℕ) : ℚ :=
  ((#[1/144, 1/144, 1/144, 1/144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, -1/144, -1/144, -1/144, 0, 0, 0, 0, 0, 0, 1/288, 1/288, 1/288, 1/288, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/288, -1/288, -1/288, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, -1/288, 0, 0, 1/288, 1/288, -1/288, -1/288, 0, 0, 0, -1/288, -1/144, 0,
    0, 1/144, 1/144, 0, 0, 0, -1/144, 1/576, 1/144, 1/144, 1/144, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1/144, 0, 0, 0, 0, 0, -1/144, 0, 0, 0, 0, 1/576, 0,
    0, 0, 0, -1/576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/12, 1/12,
    1/12, 1/12, -1/12, 0, 0, 0, -1/12, -1/12, 0, 0, 0, 0, 1/12, 0, 0, -1/12, -1/12, 1/12, 1/12, 0,
    0, 0, 1/12, 1/12, 0, 0, -1/12, -1/12, 0, 0, 0, 1/12, 0, 0, 0, 0, 1/12, 1/12, 1/12, 1/12,
    0, -1/12, -1/12, -1/12, 0, 0, 1/12, 1/12, 0, 0, 0, -1/12, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1/24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1/24, 0, 0, 0, 0, 0, 0, 0, -1/24, 0, 0, 1, -1] :
    Array ℚ)[n]?).getD 0

set_option maxHeartbeats 2000000 in
-- The weighted sum reads each of the 815 original relation coefficients at its own index.
/-- The nonzero signed lower-genus sum before the class-zero seed correction. -/
theorem signed_table : signedSum table = 1 / 288 := by decide +kernel

private theorem elliptic_seeds : ∀ p ∈ X.splittings (shifted 1),
    p.1 ≠ 0 → genusOne X p.1 = 0 := by decide +kernel

/-- On H the elliptic one-cotangent vertex with an orthogonal marking vanishes.
Retain the full recursive evaluation whenever this sewing criterion does not apply. -/
def backend : CertifiedComponents X where
  value q := if q.genus = 1 ∧ q.totalPsi = 1 ∧ q.beta = shifted 1 ∧
      ∃ a ∈ q.primaryLabels, a.primaryFactor q.beta = 0 then 0
    else (components 1).value q
  sound q := by
    split_ifs with h
    · obtain ⟨hg, hk, hb, ha⟩ := h
      rw [pointCoordinateComponent, coordinateComponent_eq]
      symm
      have hd : q.beta ≠ 0 := by rw [hb]; decide +kernel
      apply elliptic_one_psi_zero_of_primary_factor _ _ q hg hk hd _ ha
      intro d e hde hn
      apply elliptic_seeds (d, e) _ hn
      rw [X.splittings_eq]
      exact (X.effective.mem_splittings _ _ _).mpr (hde.trans hb)
    · exact (components 1).sound q

/-- Recompute the decorated contraction on the full effective class with one extra point. -/
abbrev checkedAt (n : ℕ) : Prop :=
  contraction (L24Gluing.term (representative (Fin.ofNat 280 n))) (shifted 1) backend = table n

end AxiomaticGW.BlowupTwoRuling.H.SecondShift

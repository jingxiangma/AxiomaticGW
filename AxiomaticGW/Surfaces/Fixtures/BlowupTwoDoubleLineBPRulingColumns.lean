/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPRuling

/-! # Ruling coefficients in the shifted equation for the doubled strict line

The earlier ruling H, P, N and K₂ states have coefficients 3, −4, 0 and −2.
After the ruling relations identify P and K₂ with H, their total is −3H.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineBP.Shifted

private def rulingPositions : Fin 4 → Fin 8 := ![3, 4, 5, 7]

/-- Signed entries at the original 27 source positions for the H, P, N and K₂ columns. -/
private def rulingTerm (j : Fin 4) (k : Fin 27) : ℚ :=
  match j.val with
  | 0 => if k.val = 3 ∨ k.val = 7 then 1/2 else if k.val = 5 ∨ k.val = 9 then 1 else 0
  | 1 => if k.val = 11 ∨ k.val = 19 ∨ k.val = 20 then -4/3 else 0
  | 2 => 0
  | _ => if k.val = 5 ∨ k.val = 9 then -1 else 0

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Recompute all effective splittings, node labels and placements of the additional point.
private theorem hyperplane_column (k : Fin 27) :
    weighted 3 (sourceIndex k) = rulingTerm 0 k := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- The genus-two point term includes each of the 27 original graph positions.
private theorem point_column (k : Fin 27) :
    weighted 4 (sourceIndex k) = rulingTerm 1 k := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Each zero includes the full primary projection and its signed point tails.
private theorem primary_column (k : Fin 27) :
    weighted 5 (sourceIndex k) = rulingTerm 2 k := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
-- Check the negative exceptional terms with their original inverse-metric factors.
private theorem exceptional_column (k : Fin 27) :
    weighted 7 (sourceIndex k) = rulingTerm 3 k := by
  fin_cases k <;> decide +kernel

/-- The four ruling coefficients after the exceptional-axis and ruling-point reductions. -/
theorem ruling_coefficients :
    coefficient 3 = 3 ∧ coefficient 4 = -4 ∧ coefficient 5 = 0 ∧ coefficient 7 = -2 := by
  have h (j : Fin 4) : coefficient (rulingPositions j) = ∑ k, rulingTerm j k := by
    apply Finset.sum_congr rfl
    intro k _
    fin_cases j
    · exact hyperplane_column k
    · exact point_column k
    · exact primary_column k
    · exact exceptional_column k
  have totals : ∀ j : Fin 4, ∑ k, rulingTerm j k = (![3, -4, 0, -2] : Fin 4 → ℚ) j := by
    decide +kernel
  exact ⟨(h 0).trans (totals 0), (h 1).trans (totals 1), (h 2).trans (totals 2),
    (h 3).trans (totals 3)⟩

/-- Only the hyperplane state of the earlier ruling survives in the canonical point pivot. -/
theorem point_eq_single_ruling :
    actual (BlowupTwoDoubleLine.curve, .point) =
      ((∑ k ∈ ShiftedLower.remaining, ShiftedLower.weighted k) - coefficient 0 / 960 -
        (coefficient 1 + coefficient 2) / 2880 - 3 * actual (ruling, .hyperplane)) / 2 := by
  obtain ⟨h, p, n, e⟩ := ruling_coefficients
  rw [point_eq_ruling, h, p, n, e]
  ring

end AxiomaticGW.BlowupTwoDoubleLineBP.Shifted

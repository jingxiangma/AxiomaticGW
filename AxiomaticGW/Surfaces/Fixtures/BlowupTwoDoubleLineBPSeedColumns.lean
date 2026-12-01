/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPLowerDimension
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPRulingColumns
public import AxiomaticGW.Surfaces.Fixtures.CertifiedPointCoefficients

/-! # The constant-curve divisor seeds at the shift E₁+2L

The shifted hyperplane equation has three degree-zero seed columns, each evaluated
over its complete set of 27 signed genus-two graphs with one additional point.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineBP.Shifted
open SurfaceGenusTwo

/-- The same coefficient graph evaluated on its full shifted class. -/
def seedPart (b : Fin 3) (k : Fin 27) : ℚ :=
  let j := b.castAdd 5
  L24CorrectionsReplay.fullClaim (sourceIndex k) *
    CertifiedPointCoefficients.evaluate ShiftedLower.components (terminal j)
      (L24Gluing.term (sourceIndex k)) shifted 1 labels

theorem seedPart_eq (b : Fin 3) (k : Fin 27) :
    seedPart b k = weighted (b.castAdd 5) (sourceIndex k) := by
  have ht : terminal (b.castAdd 5) = coefficientVertex X (column (b.castAdd 5)) := by
    have hv : (b.castAdd 5).val ≠ 5 := by simpa only [Fin.val_castAdd] using
      (show b.val ≠ 5 by omega)
    simp only [terminal, column, hv, if_false, firstCoefficientVertex_eq]
  have hs : SurfaceGenusZero.variableCurve (column (b.castAdd 5)) + remainderClass (b.castAdd 5) =
      shifted := by fin_cases b <;> decide +kernel
  rw [seedPart, weighted, CertifiedPointCoefficients.evaluate_eq _ _ _ ht,
    remainderPointCoefficient_eq X _ _ ht, hs]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Each of the 81 full graph coefficients uses the original cotangent pullback at E₁+2L.
/-- All three seed columns vanish separately in the shifted pivot. -/
theorem seed_coefficients (b : Fin 3) : coefficient (b.castAdd 5) = 0 := by
  unfold coefficient
  simp only [← seedPart_eq]
  fin_cases b <;> decide +kernel

/-- The point pivot depends only on the two shifted lower-genus quantities. -/
theorem point_eq_lower_ruling :
    actual (BlowupTwoDoubleLine.curve, .point) =
      ((∑ k ∈ ShiftedLower.remaining, ShiftedLower.weighted k) -
        3 * actual (ruling, .hyperplane)) / 2 := by
  rw [point_eq_single_ruling, show coefficient 0 = 0 from seed_coefficients 0,
    show coefficient 1 = 0 from seed_coefficients 1,
    show coefficient 2 = 0 from seed_coefficients 2]
  ring

end AxiomaticGW.BlowupTwoDoubleLineBP.Shifted

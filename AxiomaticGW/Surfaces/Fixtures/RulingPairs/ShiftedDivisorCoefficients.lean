/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.CertifiedPointCoefficients
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ShiftedOrthogonal

/-! # Dimension-pruned class-zero divisor columns in the ruling H pivots

The full curve at the signed coefficient vertex includes the exceptional shift
and carries one extra point. The genus-two relation has 27 graphs in these columns.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H
open SurfaceGenusTwo SurfaceGenusTwoBlowupHUniform
open SurfaceGenusZero (variableCurve)
open _root_.AxiomaticGW.BlowupTwoLineH (zeroColumn labels)

/-- The signed original L24 source at a specified constant-class divisor column. -/
def seedPart (i : Fin 2) (b : SurfaceBasisLabel X) (j : Fin 815) : ℚ :=
  L24CorrectionsReplay.fullClaim j * CertifiedPointCoefficients.evaluate
    (orthogonalComponents i) (firstCoefficientVertex X 0 b 0) (L24Gluing.term j)
    (shifted i) 1 labels

/-- The dimension-pruned source preserves all 27 signed genus-two contributions. -/
theorem divisorCoefficient_eq_seedParts (i : Fin 2) (b : SurfaceBasisLabel X) :
    divisorCoefficient i b = ∑ j ∈ genusTwoFrame, seedPart i b j := by
  unfold divisorCoefficient
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seedPart, CertifiedPointCoefficients.evaluate_eq _ (zeroColumn b) _
    (firstCoefficientVertex_eq (X := X) 0 b 0), remainderPointCoefficient_eq X (zeroColumn b) _
    (firstCoefficientVertex_eq (X := X) 0 b 0), show variableCurve (zeroColumn b) = 0 from rfl,
    zero_add]

private def divisor : Fin 3 → SurfaceBasisLabel X := ![.hyperplane, .exceptional 0, .exceptional 1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
-- Evaluate the full original 27-term sum on the shifted class 2E₁ + L in each column.
private theorem first_seed_sum_zero (k : Fin 3) :
    ∑ j ∈ genusTwoFrame, seedPart 0 (divisor k) j = 0 := by
  fin_cases k <;> decide +kernel

/-- At 2E₁ + L the three class-zero seed columns vanish separately. -/
theorem first_seed_coefficients :
    divisorCoefficient 0 .hyperplane = 0 ∧ divisorCoefficient 0 (.exceptional 0) = 0 ∧
      divisorCoefficient 0 (.exceptional 1) = 0 :=
  ⟨(divisorCoefficient_eq_seedParts 0 _).trans (first_seed_sum_zero 0),
    (divisorCoefficient_eq_seedParts 0 _).trans (first_seed_sum_zero 1),
    (divisorCoefficient_eq_seedParts 0 _).trans (first_seed_sum_zero 2)⟩

/-- The first ruling H pivot equals the lower-genus constant of its shifted L24 equation. -/
theorem first_value_eq_constant : SurfaceGenusTwoBlowupRecursion.values 0 (state 0) =
    SurfaceGenusTwoBlowupScalar.constant 0 (state 0) := by
  obtain ⟨hh, h₁, h₂⟩ := first_seed_coefficients
  rw [value_eq, hh, h₁, h₂, zero_div, add_zero, zero_div, sub_zero, sub_zero]

end AxiomaticGW.BlowupTwoRuling.H

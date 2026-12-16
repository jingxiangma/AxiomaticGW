/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ShiftedDivisorCoefficients

/-! # The three class-zero seed columns of the second shifted ruling -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H
open SurfaceGenusTwoBlowupHUniform

set_option Elab.async false
set_option maxRecDepth 65536

private def seedLabel : Fin 3 → SurfaceBasisLabel X :=
  ![.hyperplane, .exceptional 0, .exceptional 1]

set_option maxHeartbeats 8000000 in
-- Each seed column recomputes the 27 original genus-two graphs at E₁ + E₂ + L.
private theorem second_seed_sum (k : Fin 3) :
    ∑ j ∈ genusTwoFrame, seedPart 1 (seedLabel k) j = ![(3 : ℚ), 1, 0] k := by
  fin_cases k <;> decide +kernel

/-- The H and E₁ columns have nonzero coefficients in the fixed E₁ shift of E₂ + L. -/
theorem second_seed_coefficients :
    divisorCoefficient 1 .hyperplane = 3 ∧ divisorCoefficient 1 (.exceptional 0) = 1 ∧
      divisorCoefficient 1 (.exceptional 1) = 0 :=
  ⟨(divisorCoefficient_eq_seedParts 1 _).trans (second_seed_sum 0),
    (divisorCoefficient_eq_seedParts 1 _).trans (second_seed_sum 1),
    (divisorCoefficient_eq_seedParts 1 _).trans (second_seed_sum 2)⟩

end AxiomaticGW.BlowupTwoRuling.H

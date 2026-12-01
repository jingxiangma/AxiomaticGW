/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Frame

/-! # Unweighted contractions of the two shifts on a named original L24 graph -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources
open GluingExpression SurfacePointBenchmarkCache SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLineBP.Shifted (X shifted labels)

/-- The original primary or decorated contraction with its single extra point. -/
def contraction (z : CotangentTerm 2 (Fin 4)) (beta : X.Curve)
    (c : CertifiedComponents X) : ℚ :=
  if z.expression.noCotangent z.decoration then
    SurfaceGenusOne.primaryGraphDimensionEval X (genusZero X) (genusOne X)
      z.expression beta 1 labels
  else z.expression.dimensionPointContraction X (BlowupTwoRuling.H.lowerVertex c)
    z.decoration z.labels beta 1 labels

/-- Original unweighted numbers on E₁+2L and 2E₁+L for this decorated graph. -/
def contractions (z : CotangentTerm 2 (Fin 4)) : ℚ × ℚ :=
  (contraction z shifted BlowupTwoDoubleLineBP.ShiftedLower.components,
   contraction z (BlowupTwoRuling.H.shifted 0) (BlowupTwoRuling.H.orthogonalComponents 0))

private theorem factors (i : Fin 815) :
    let z := L24Gluing.term i
    let w := L24CorrectionsReplay.fullClaim i
    terms i = if w = 0 ∨ 2 ≤ z.expression.maxComponentGenus then (0, 0)
      else (w * (contractions z).1, w * (contractions z).2) := by
  dsimp only
  unfold terms BlowupTwoDoubleLineBP.ShiftedLower.dimensionWeighted
    BlowupTwoRuling.H.dimensionWeighted contractions contraction
  dsimp only
  split_ifs <;> rfl

/-- A checked zero for the displayed graph implies both original signed terms at its index.
The graph and representative bindings are checked separately from the contraction. -/
theorem atSource (n : ℕ) (j : Fin 815) (z : CotangentTerm 2 (Fin 4))
    (hv : contractions z = (0, 0))
    (index : representative (Fin.ofNat 280 n) = j := by decide +kernel)
    (shape : L24Gluing.term j = z := by rfl) : vanishesAt n := by
  change terms (representative _) = _
  rw [index, factors, shape, hv]
  simp only [mul_zero, ite_self]

end AxiomaticGW.BlowupTwoShiftedPointSources

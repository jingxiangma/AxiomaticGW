/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPLower
public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Fourth
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ShiftedOrthogonal

/-! # Lower-genus sources in the shifted hyperplane equation for twice the strict line

Splittings and extra point assignments are tested for virtual dimension before evaluating
their decorated vertices. A single-cotangent vertex in the full class E₁+2L vanishes by
the orthogonality of its nonzero primary splittings.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLineBP.ShiftedLower
open SurfaceGenusTwo SurfacePointBenchmarkCache SurfaceGenusTwoPositiveSquare GluingExpression
open SurfaceLowGenusPointCache
open BlowupTwoDoubleLineBP.Shifted (X shifted labels)

/-- Orthogonal sewing on the full class followed by exact marked lookup on lower classes. -/
def components : CertifiedComponents X where
  value q := if q.genus ≤ 1 ∧ q.totalPsi = 1 ∧ q.beta = shifted then 0
    else (BlowupTwoRuling.H.withStrictLine BlowupTwoDoubleLinePairComponents.Fourth.backend).value q
  sound q := by
    split_ifs with h
    · rw [pointCoordinateComponent, coordinateComponent_eq,
        BlowupTwoShiftedPrimaries.component_zero 0 q (h.2.2.trans (by decide +kernel)) h.1 h.2.1]
    · exact (BlowupTwoRuling.H.withStrictLine
        BlowupTwoDoubleLinePairComponents.Fourth.backend).sound q

/-- Complete signed contraction, with dimension pruning before each decorated splitting. -/
def dimensionWeighted (j : Fin 815) : ℚ :=
  let z := L24Gluing.term j
  let w := L24CorrectionsReplay.fullClaim j
  if w = 0 ∨ 2 ≤ z.expression.maxComponentGenus then 0 else
  if z.expression.noCotangent z.decoration then
    w * SurfaceGenusOne.primaryGraphDimensionEval X (genusZero X) (genusOne X)
      z.expression shifted 1 labels
  else w * z.expression.dimensionPointContraction X (BlowupTwoRuling.H.lowerVertex components)
    z.decoration z.labels shifted 1 labels

/-- Every pruned term equals its original weighted lower-genus source at E₁+2L. -/
theorem dimensionWeighted_eq (j : Fin 815) : dimensionWeighted j = weighted j := by
  have hg : VertexPointDimension (BlowupTwoRuling.H.lowerVertex components) := by
    rw [BlowupTwoRuling.H.lowerVertex_eq_pullback]
    exact pointPullback_dimension
      (BlowupTwoRulingInterior.FullSquares.component_graded components _)
  unfold dimensionWeighted weighted
  dsimp only
  split_ifs with hw hp
  · rfl
  · rfl
  · rw [dimensionPointContraction_eq hg, BlowupTwoRuling.H.lowerVertex_eq,
      guardedConstantPointContractionWithPoints_eq X _ _ (genusZero_eq X) (genusOne_eq X),
      guardedConstantPointContraction, if_neg (not_or.mp hw).2]

end AxiomaticGW.BlowupTwoDoubleLineBP.ShiftedLower

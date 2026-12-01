/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.CertifiedComponentLayers
public import AxiomaticGW.Surfaces.DecoratedPointDimension
public import AxiomaticGW.Surfaces.GenusTwoPointCoefficients

/-! # Dimension-pruned coefficients of the normalized genus-two relation

The genus-two vertex extracts its requested monomial. Each rational and elliptic
vertex uses its certified reconstruction. The virtual dimension can then prune
ineffective point distributions before summing over their node labels.
-/

@[expose] public section
namespace AxiomaticGW.SurfaceGenusTwo.CertifiedPointCoefficients
open GluingExpression SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
open SurfacePointBenchmarkCache SurfacePolynomialReduction
variable {X : SurfaceTarget}

/-- A full labelled coefficient vertex using the certified lower-genus components. -/
def vertex (c : CertifiedComponents X) (f : SurfaceVertexValues X ℚ) :
    SurfaceVertexValues X ℚ :=
  fun g S _ h beta k a ↦
    let q := SurfaceAncestorKey.ofLabels g S h beta k a
    if q.DimensionCompatible then if g ≤ 1 then c.value q else f g S h beta k a else 0

private theorem vertex_eq (c : CertifiedComponents X) (v : Variable X) (f : SurfaceVertexValues X ℚ)
    (hf : f = coefficientVertex X v) : vertex c f = coefficientVertex X v := by
  subst f
  funext g S inst h beta k a
  let q := SurfaceAncestorKey.ofLabels g S h beta k a
  have hgen : q.genus = g := rfl
  by_cases hd : q.DimensionCompatible
  · by_cases hg : g ≤ 1
    · have h2 : g ≠ 2 := by omega
      change (if q.DimensionCompatible then if g ≤ 1 then c.value q else _ else 0) = _
      rw [if_pos hd, if_pos hg, c.sound, pointCoordinateComponent, coordinateComponent_eq,
        componentValue_eq X _ _ (genusZero_eq X) (genusOne_eq X), coefficientVertex, if_neg h2]
      change _ = RationalTerms.coefficient (residualTerms q) 0
      rw [residualTerms, if_pos hd, if_pos (hgen ▸ hg), RationalTerms.coefficient_term, if_pos rfl]
    · change (if q.DimensionCompatible then if g ≤ 1 then c.value q else _ else 0) = _
      rw [if_pos hd, if_neg hg]
  · change (if q.DimensionCompatible then _ else 0) = _
    rw [if_neg hd]
    by_cases h2 : g = 2
    · rw [coefficientVertex, if_pos h2]
      change _ = RationalTerms.coefficient (RationalTerms.affineSubstitute _ (residualTerms q)) _
      rw [residualTerms, if_neg hd, RationalTerms.coefficient_affineSubstitute_zero]
    · rw [coefficientVertex, if_neg h2]
      change _ = RationalTerms.coefficient (residualTerms q) _
      rw [residualTerms, if_neg hd, RationalTerms.coefficient_zero]

private theorem vertex_graded (c : CertifiedComponents X) (f : SurfaceVertexValues X ℚ) :
    GradedVertex (vertex c f) := by
  intro g S _ h beta k a hd
  rw [vertex, if_neg ((virtualDefect_ofLabels g S h beta k a).not.mpr hd)]

/-- Compute the coefficient at a full curve class, including signed tails of all added points. -/
def evaluate (c : CertifiedComponents X) (f : SurfaceVertexValues X ℚ)
    {S : Type} [Fintype S] (z : CotangentTerm 2 S) (beta : X.Curve)
    (n : ℕ) (a : S → SurfaceBasisLabel X) : ℚ :=
  if z.expression.maxComponentGenus = 2 then
    z.expression.dimensionPointContraction X (SurfacePointPullback.vertex X (vertex c f))
      z.decoration z.labels beta n a
  else 0

/-- Every coefficient equals the original normalized polynomial contraction. -/
theorem evaluate_eq (c : CertifiedComponents X) (v : Variable X) (f : SurfaceVertexValues X ℚ)
    (hf : f = coefficientVertex X v) {S : Type} [Fintype S]
    (z : CotangentTerm 2 S) (beta : X.Curve) (n : ℕ) (a : S → SurfaceBasisLabel X) :
    evaluate c f z beta n a = pointCoefficient X v z beta n a := by
  rw [evaluate, pointCoefficient,
    dimensionPointContraction_eq (pointPullback_dimension (vertex_graded c f)),
    scalarPointContraction_eq, vertex_eq c v f hf]

end AxiomaticGW.SurfaceGenusTwo.CertifiedPointCoefficients

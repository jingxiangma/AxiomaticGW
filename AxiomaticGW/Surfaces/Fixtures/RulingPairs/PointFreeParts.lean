/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Fourth
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.DimensionSources

/-! # Component reuse in the two-marked ruling squares

The mixed transfer needs the same lower-genus vertices at zero and on the strict
line as the double-line pair calculation. On the full pencil each miss in a
cotangent layer checks the virtual dimension of its children before recurring.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior.FullSquares
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare GluingExpression
open BlowupTwoRuling

/-- Reuse exact-key hits on the proper classes and the checked ruling singleton
layers. Only the fallback on a miss changes, at each preceding cotangent degree. -/
def pairBackend (i : Fin 2) : CertifiedComponents X :=
  let base : CertifiedComponents X := {
    value := fun q ↦ if q.beta = X.exceptionalCurve i then
      (BlowupTwoDoubleExceptionalInteriorPairs.Fourth.backend i).value q
      else BlowupTwoDoubleLinePairComponents.Fourth.backend.value q
    sound := by
      intro q
      split
      · exact (BlowupTwoDoubleExceptionalInteriorPairs.Fourth.backend i).sound q
      · exact BlowupTwoDoubleLinePairComponents.Fourth.backend.sound q }
  let one := fullLayer i base.withVirtualDimension 1 fun s ↦
    (First.indices i s).map fun j ↦ (initial i).entry (First.key i j)
      (First.values j) (First.accepted i j)
  let two := fullLayer i one.withVirtualDimension 2 fun s ↦
    (Second.indices i s).map fun j ↦ (First.backend i).entry (Second.key i j)
      (Second.values j) (Second.accepted i j)
  let three := fullLayer i two.withVirtualDimension 3 fun s ↦
    (Third.indices i s).map fun j ↦ (Second.backend i).entry (Third.key i j)
      (Third.values j) (Third.accepted i j)
  fullLayer i three.withVirtualDimension 4 (fun _ ↦ [])

/-- An individual signed contribution with the same smooth correction, graph
labels, powers and ordered curve splittings as the full ruling calculation. -/
def pointFreePart (i : Fin 2) (r : Fin 21) (g : Fin 11) : ℚ :=
  let q := key i r
  let h := has_square i r
  let n := q.orderedInsertions.length - 1
  let v := (pairBackend i).vertex (SingletonVertices.next i)
  let atGraph (z : CotangentTerm 2 (ExtraMarkings n (Fin 1))) :=
    dimensionExternal v z q.beta (squareLowerPowers q h) (q.orderedLabels ∘ squareFrame q h)
  Fin.cases (((fundamentalCorrections GenusTwoPsiSquare.stableArity (fun _ : Fin 1 ↦ 2) n).map
    fun t ↦ -(t.1 : ℚ) * atGraph t.2).sum)
    (fun j ↦ (((GenusTwoPsiSquare.boundaryCotangentTerm j).addMarkings n).map
      fun t ↦ -(-GenusTwoPsiSquare.boundary (GenusTwoPsiSquare.boundaryIndex j) * (t.1 : ℚ)) *
        atGraph t.2).sum) g

/-- The two component evaluators agree for every original graph and profile. -/
theorem pointFreePart_eq (i : Fin 2) (r : Fin 21) (g : Fin 11) :
    pointFreePart i r g = dimensionPart i r g := by
  simp only [pointFreePart, dimensionPart, CertifiedComponents.vertex_eq]

end AxiomaticGW.BlowupTwoRulingInterior.FullSquares

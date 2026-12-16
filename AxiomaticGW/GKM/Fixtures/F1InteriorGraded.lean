/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1InteriorSources
public import AxiomaticGW.Surfaces.DecoratedPointDimension

/-! # Virtual dimension in the pulled square on the first blowup

The contraction checks the degree of each subtree before evaluating its
other vertices. The distinguished marking, external powers, multiplicities
and the signed fundamental correction are unchanged. -/

@[expose] public section
namespace AxiomaticGW.GKM.F1Interior.Graded
open GluingExpression SurfaceGenusTwo SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

theorem respects (c : CertifiedComponents X) (next : SurfaceAncestorKey X → ℚ) :
    GradedVertex (c.vertex next) := by
  intro g S _ h beta k a hd
  have hq := (SurfaceLowGenusPointCache.virtualDefect_ofLabels g S h beta k a).not.mpr hd
  simp only [CertifiedComponents.vertex, if_neg hq]

def contract (v : SurfaceVertexValues X ℚ) {g : ℕ} {S : Type} [Fintype S]
    (z : CotangentTerm g S) (b : X.Curve) (k : S → ℕ) (a : S → SurfaceBasisLabel X) : ℚ :=
  z.expression.dimensionPointContraction X (SurfacePointPullback.vertex X v)
    (z.expression.withExternalPowers z.decoration k) z.labels b 0 a

theorem contract_eq (v : SurfaceVertexValues X ℚ) (hv : GradedVertex v)
    {g : ℕ} {S : Type} [Fintype S] (z : CotangentTerm g S) (b : X.Curve)
    (k : S → ℕ) (a : S → SurfaceBasisLabel X) :
    contract v z b k a = externalScalar X v z b k a := by
  rw [contract, dimensionPointContraction_eq (pointPullback_dimension hv),
    scalarPointContraction_eq, externalScalar,
    ← zeroPointContraction_eq X (SurfacePointPullback.vertex X v)]
  rw [SurfacePointPullback.vertex]

/-- All eleven sources, including the correction from the square at the marked point. -/
def part (v : SurfaceVertexValues X ℚ) (n : ℕ) (beta : X.Curve)
    (k : ExtraMarkings n (Fin 1) → ℕ) (a : ExtraMarkings n (Fin 1) → SurfaceBasisLabel X) :
    Fin 11 → ℚ := Fin.cases
  (((fundamentalCorrections GenusTwoPsiSquare.stableArity (fun _ : Fin 1 ↦ 2) n).map
    fun t ↦ -(t.1 : ℚ) * contract v t.2 beta k a).sum)
  (fun i ↦ (((GenusTwoPsiSquare.boundaryCotangentTerm i).addMarkings n).map
    fun t ↦ -(-GenusTwoPsiSquare.boundary (GenusTwoPsiSquare.boundaryIndex i) * (t.1 : ℚ)) *
      contract v t.2 beta k a).sum)

theorem part_eq (c : CertifiedComponents X) (next : SurfaceAncestorKey X → ℚ)
    (n : ℕ) (beta : X.Curve) (k : ExtraMarkings n (Fin 1) → ℕ)
    (a : ExtraMarkings n (Fin 1) → SurfaceBasisLabel X) :
    part (c.vertex next) n beta k a = pulledSquarePart (c.vertex next) n beta k a := by
  funext g
  simp only [part, pulledSquarePart, contract_eq _ (respects c next)]

def leadingPart (c : CertifiedComponents X) (i : Fin 239) (hi : i ≠ 110) (g : Fin 11) : ℚ :=
  let q := leading i
  let hs := (square_frame i hi).2
  part (c.vertex atVertex) (q.orderedInsertions.length - 1) q.beta
    (squareLowerPowers q hs) (q.orderedLabels ∘ squareFrame q hs) g

theorem leadingPart_eq (c : CertifiedComponents X) (i : Fin 239) (hi : i ≠ 110) (g : Fin 11) :
    leadingPart c i hi g = squarePart c i hi g := by
  simp only [leadingPart, squarePart, part_eq]

end AxiomaticGW.GKM.F1Interior.Graded

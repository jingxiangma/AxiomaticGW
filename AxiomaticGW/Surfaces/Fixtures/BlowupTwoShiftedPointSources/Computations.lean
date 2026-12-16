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

/-- Evaluate the grading-compatible split, testing its left value for zero first. -/
def leftProduct (left right : ℕ → ℚ) (n : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then
    let m := n - k.toNat
    let v := left m
    if v = 0 then 0 else (n.choose k.toNat : ℚ) * (v * right k.toNat)
  else 0

/-- Below the outer loops and relabellings, test an undecorated left vertex before its
decorated sibling. Child contractions use the ordinary dimension-pruned evaluator. -/
def leftContraction (X : SurfaceTarget) (v : ℕ → SurfaceCotangentVertexValues X ℚ) :
    {g : ℕ} → {S : Type} → [Fintype S] → (x : GluingExpression g S) →
    x.CotangentDecoration → x.DecidableLabels → X.Curve → ℕ → (S → SurfaceBasisLabel X) → ℚ
  | _, _, _, @fundamental g S _ h, d, l, beta, n, a => v n g S h d l beta a
  | _, _, _, @relabel _ _ _ _ _ e x, d, l, beta, n, a =>
    leftContraction X v x d l beta n (a ∘ e)
  | _, _, _, @separating _ _ _ _ _ _ x y, d, l, beta, n, a =>
    if (n : ℤ) ≠ (x.separating y).cotangentPointDemand d beta a then 0 else
    let product := if x.gluedCotangentDegree d.1 = 0 then leftProduct else selectedPointProduct
    X.sumSubcurves beta fun c ↦ ∑ b : SurfaceBasisLabel X, b.inverseWeight *
      product
        (fun m ↦ x.dimensionPointContraction X v d.1 l.1 c m (Option.elim · b (a ∘ Sum.inl)))
        (fun m ↦ y.dimensionPointContraction X v d.2 l.2 (beta - c) m
          (Option.elim · b.dual (a ∘ Sum.inr))) n
        (y.cotangentPointDemand d.2 (beta - c) (Option.elim · b.dual (a ∘ Sum.inr)))
  | _, _, _, @nonseparating _ _ _ x, d, l, beta, n, a =>
    ∑ b : SurfaceBasisLabel X, b.inverseWeight * leftContraction X v x d l beta n
      (Option.elim · b (fun t ↦ Option.elim t b.dual a))

private theorem leftProduct_eq (f r : ℕ → ℚ) (n : ℕ) (k : ℤ) :
    leftProduct f r n k = selectedPointProduct f r n k := by
  by_cases hk : 0 ≤ k ∧ k ≤ (n : ℤ)
  · simp only [leftProduct, selectedPointProduct, if_pos hk]
    split_ifs <;> simp_all only [zero_mul, mul_zero]
  · simp only [leftProduct, selectedPointProduct, if_neg hk]

/-- At the first separating node only the order of evaluating the factors changes. -/
theorem leftContraction_eq (X : SurfaceTarget) (v : ℕ → SurfaceCotangentVertexValues X ℚ)
    {g : ℕ} {S : Type} [Fintype S] (x : GluingExpression g S)
    (d : x.CotangentDecoration) (l : x.DecidableLabels) (beta : X.Curve) (n : ℕ)
    (a : S → SurfaceBasisLabel X) :
    leftContraction X v x d l beta n a = x.dimensionPointContraction X v d l beta n a := by
  induction x generalizing beta n with
  | fundamental => rfl
  | relabel e x ih => exact ih d l beta n (a ∘ e)
  | separating x y _ _ =>
    have h : leftProduct = selectedPointProduct := funext fun f ↦ funext fun r ↦
      funext fun m ↦ funext fun k ↦ leftProduct_eq f r m k
    simp only [leftContraction, dimensionPointContraction, h, ite_self]
  | nonseparating x ih => simp only [leftContraction, dimensionPointContraction, ih]

/-- The original primary or decorated contraction with its single extra point. -/
def contraction (z : CotangentTerm 2 (Fin 4)) (beta : X.Curve)
    (c : CertifiedComponents X) : ℚ :=
  if z.expression.noCotangent z.decoration then
    SurfaceGenusOne.primaryGraphDimensionEval X (genusZero X) (genusOne X)
      z.expression beta 1 labels
  else leftContraction X
    (BlowupTwoRuling.H.lowerVertex (BlowupTwoShiftedPrimaries.ellipticComponents c))
    z.expression z.decoration z.labels beta 1 labels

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
  simp only [leftContraction_eq, BlowupTwoRuling.H.lowerVertex_eq]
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

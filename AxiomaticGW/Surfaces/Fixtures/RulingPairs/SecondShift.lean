/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Agreements
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Computations

/-! # The second ruling's shifted L24 constant

The fixed shift by E₁ takes E₂ + L to the full line class H. The external labels
H,E₁,E₁,E₁ and the extra point agree with those of the previous shifted rows.
Reuse their marked graph identifications, retaining the relation coefficient of
each original source even when its unweighted contraction is nonzero.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRuling.H.SecondShift
open GluingExpression SurfaceGenusTwo SurfacePointBenchmarkCache SurfaceGenusTwoPositiveSquare
open BlowupTwoShiftedPointSources
open _root_.AxiomaticGW.BlowupTwoLineH (labels)

private theorem contraction_eq (c : CertifiedComponents X) (z : CotangentTerm 2 (Fin 4))
    (hg : z.expression.maxComponentGenus < 2) :
    contraction z (shifted 1) c =
      guardedConstantPointContraction X z (shifted 1) 1 labels := by
  rw [guardedConstantPointContraction_of_lt _ _ hg, contraction]
  by_cases hd : z.expression.noCotangent z.decoration = true
  · have hl : z.expression.maxComponentGenus ≤ 1 := by omega
    rw [if_pos hd, (GluingExpression.noCotangent_eq_true _ _).mp hd,
      SurfaceGenusOne.primaryGraphDimensionEval_eq,
      primaryGraphEval_pointContraction_eq X _ _ _ hl z.labels,
      primaryConstantPointVertex_eq X (genusZero X) (genusOne X) (genusZero_eq X) (genusOne_eq X),
      scalarPointContraction_eq]
  · have hv : VertexPointDimension
        (lowerVertex (BlowupTwoShiftedPrimaries.ellipticComponents c)) := by
      rw [lowerVertex_eq_pullback]
      exact pointPullback_dimension
        (BlowupTwoRulingInterior.FullSquares.component_graded _ _)
    rw [if_neg hd, leftContraction_eq, dimensionPointContraction_eq hv, lowerVertex_eq]

private theorem stripped_eq (j : Fin 815)
    (hg : (L24Gluing.term j).expression.maxComponentGenus < 2) :
    guardedConstantPointContraction X (L24Gluing.term j) (shifted 1) 1 labels =
      eval (SurfacePointPullback.vertex X (constantVertex X)) (shifted 1) 1 (stripped j) := by
  rw [guardedConstantPointContraction_of_lt _ _ hg]
  unfold stripped
  dsimp only
  split
  · rfl
  · apply raw_eq

/-- The lower-genus sum with its original signed coefficients and all zero positions. -/
def signedSum (v : ℕ → ℚ) : ℚ :=
  ∑ j : Fin 815, if position j < 280 then L24CorrectionsReplay.fullClaim j * v (position j)
    else 0

/-- Unweighted contractions of all 280 representatives determine the original H constant. -/
theorem constant_eq (c : CertifiedComponents X) (v : ℕ → ℚ)
    (h : ∀ k : Fin 280, contraction (L24Gluing.term (representative k)) (shifted 1) c = v k.val) :
    SurfaceGenusTwoBlowupScalar.constant 0 (state 1) = signedSum v := by
  have he : X.effective.energy (curve 1) = 2 := by decide +kernel
  rw [state, SurfaceGenusTwoBlowupScalar.constant, he, show (2 : ℕ) - 1 = 1 from rfl,
    L24Relation.pointConstantGuarded_eq_fullFrame, signedSum]
  apply Finset.sum_congr rfl
  intro j _
  change L24CorrectionsReplay.fullClaim j *
    guardedConstantPointContraction X (L24Gluing.term j) (shifted 1) 1 labels = _
  by_cases hi : position j < 280
  · let k : Fin 280 := ⟨position j, hi⟩
    have ha : assigned j = representative k := dif_pos hi
    have hk := (representative_active k).2
    have hv := h k
    rw [contraction_eq _ _ hk, stripped_eq _ hk] at hv
    rw [if_pos hi, stripped_eq _ ((active j).mp hi).2, agreement j, ha, hv]
  · rw [if_neg hi]
    by_cases hw : L24CorrectionsReplay.fullClaim j = 0
    · rw [hw, zero_mul]
    · have hg : ¬(L24Gluing.term j).expression.maxComponentGenus < 2 :=
        fun hg ↦ hi ((active j).mpr ⟨hw, hg⟩)
      rw [guardedConstantPointContraction_eq_zero X _ (by omega), mul_zero]

end AxiomaticGW.BlowupTwoRuling.H.SecondShift

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Transfer

/-! # The two complete lower-genus shifted constants from their representative contractions -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources
open GluingExpression SurfaceGenusTwo SurfacePointBenchmarkCache
open BlowupTwoLineH (labels)
open BlowupTwoDoubleLineBP.Shifted (X shifted)

private def original (beta : X.Curve) (j : Fin 815) : ℚ :=
  L24CorrectionsReplay.fullClaim j * guardedConstantPointContraction X (L24Gluing.term j)
    beta 1 labels

private theorem strict_term (j : Fin 815) : (terms j).1 = original shifted j :=
  (BlowupTwoDoubleLineBP.ShiftedLower.dimensionWeighted_eq j).trans
    (BlowupTwoDoubleLineBP.ShiftedLower.weighted_eq j)

private theorem ruling_term (j : Fin 815) :
    (terms j).2 = original (BlowupTwoRuling.H.shifted 0) j := by
  change BlowupTwoRuling.H.dimensionWeighted _ 0 j = _
  rw [BlowupTwoRuling.H.dimensionWeighted_eq]
  symm
  let z := L24Gluing.term j
  by_cases hw : L24CorrectionsReplay.fullClaim j = 0
  · simp only [original, BlowupTwoRuling.H.weighted, hw, true_or, if_true, zero_mul]
  by_cases hg : 2 ≤ z.expression.maxComponentGenus
  · simp only [original, BlowupTwoRuling.H.weighted, guardedConstantPointContraction, z, hg,
      or_true, if_true, mul_zero]
  have hl : z.expression.maxComponentGenus ≤ 1 := by omega
  have hp := primaryConstantPointVertex_eq X (genusZero X) (genusOne X)
    (genusZero_eq X) (genusOne_eq X)
  unfold original BlowupTwoRuling.H.weighted
  change _ = (if _ ∨ 2 ≤ z.expression.maxComponentGenus then _ else _)
  rw [if_neg (not_or_intro hw hg), guardedConstantPointContraction, if_neg hg]
  by_cases hd : z.expression.noCotangent z.decoration = true
  · rw [if_pos hd, (GluingExpression.noCotangent_eq_true _ _).mp hd,
      SurfaceGenusOne.primaryGraphDimensionEval_eq,
      primaryGraphEval_pointContraction_eq X _ _ _ hl z.labels, hp,
      scalarPointContraction_eq]
  · rw [if_neg hd]
    simp only [BlowupTwoRuling.H.lowerVertex_eq]

private theorem eval_stripped (j : Fin 815) (beta : X.Curve) :
    let z := L24Gluing.term j
    z.expression.scalarPointContraction X (SurfacePointPullback.vertex X (constantVertex X))
      z.decoration z.labels beta 1 labels =
        eval (SurfacePointPullback.vertex X (constantVertex X)) beta 1 (stripped j) := by
  dsimp only
  unfold stripped
  dsimp only
  split
  · rfl
  · apply raw_eq

/-- A relabelling preserves the unweighted zero, even if the two relation weights differ. -/
private theorem transfer {j k : Fin 815} {beta : X.Curve} (h : stripped j = stripped k)
    (hj : (L24Gluing.term j).expression.maxComponentGenus < 2)
    (hk : (L24Gluing.term k).expression.maxComponentGenus < 2)
    (hw : L24CorrectionsReplay.fullClaim k ≠ 0) (hz : original beta k = 0) :
    original beta j = 0 := by
  unfold original at hz ⊢
  rw [guardedConstantPointContraction_of_lt _ _ hk, eval_stripped] at hz
  rw [guardedConstantPointContraction_of_lt _ _ hj, eval_stripped, h,
    (mul_eq_zero.mp hz).resolve_left hw, mul_zero]

private theorem from_representatives {beta : X.Curve} (j : Fin 815)
    (hs : stripped j = stripped (assigned j))
    (hz : ∀ k : Fin 280, original beta (representative k) = 0) : original beta j = 0 := by
  by_cases hi : position j < 280
  · let k : Fin 280 := ⟨position j, hi⟩
    have ha : assigned j = representative k := dif_pos hi
    have hk := representative_active k
    exact transfer (hs.trans (congrArg stripped ha)) ((active j).mp hi).2 hk.2 hk.1 (hz k)
  · by_cases hw : L24CorrectionsReplay.fullClaim j = 0
    · rw [original, hw, zero_mul]
    · have hg : ¬(L24Gluing.term j).expression.maxComponentGenus < 2 :=
        fun hg ↦ hi ((active j).mpr ⟨hw, hg⟩)
      rw [original, guardedConstantPointContraction_eq_zero X _ (by omega), mul_zero]

/-- Transport the checked representative zeros back to the original 815 positions. -/
theorem all_terms_zero
    (hs : ∀ j : Fin 815, stripped j = stripped (assigned j))
    (hv : ∀ k : Fin 280, terms (representative k) = (0, 0)) (j : Fin 815) :
    terms j = (0, 0) := by
  apply Prod.ext
  · exact (strict_term j).trans (from_representatives j (hs j) fun k ↦
      (strict_term _).symm.trans (congrArg Prod.fst (hv k)))
  · exact (ruling_term j).trans (from_representatives j (hs j) fun k ↦
      (ruling_term _).symm.trans (congrArg Prod.snd (hv k)))

end AxiomaticGW.BlowupTwoShiftedPointSources

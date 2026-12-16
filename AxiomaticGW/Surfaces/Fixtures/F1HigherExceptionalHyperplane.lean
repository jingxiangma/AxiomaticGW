/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.CertifiedComponentLayers
public import AxiomaticGW.Surfaces.GenusTwoBlowupPPrimarySupport
public import AxiomaticGW.Surfaces.GenusTwoOneMarkingTransfer
public import AxiomaticGW.Surfaces.GenusTwoOneMarkingSquare

/-! # Hyperplane descendants on the third and fourth exceptional multiples of F₁

The hyperplane and point columns vanish together under the calibration recurrence.
This removes every positive tail. The ten cotangent-square contractions determine
the remaining one-marked ancestor from the lower-genus component tables alone.
-/

@[expose] public section
namespace AxiomaticGW.F1HigherExceptionalHyperplane

open SurfaceGenusTwo GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare SurfaceDescendant

/-- The surface with effective coordinates ordered as exceptional and fiber. -/
abbrev X := SurfaceTarget.hirzebruchOne

/-- Multiplicity three for `false` and four for `true`. -/
def degree (b : Bool) : ℕ := if b then 4 else 3

/-- Pure exceptional class of the specified multiplicity. -/
def beta (b : Bool) : X.Curve := ![degree b, 0]

private theorem split_degree {c : X.Curve} (hc : X.planeDegree c = 0)
    {t : X.Curve × X.Curve} (ht : t ∈ X.positiveTailSplittings c) :
    X.planeDegree t.2 = 0 := by
  rw [X.positiveTailSplittings_eq] at ht
  have hs := ((X.effective.mem_positiveTailSplittings t.1 t.2 c).mp ht).1
  rw [← hs, map_add] at hc
  exact (Nat.add_eq_zero_iff.mp hc).2

private theorem cup_support : ∀ i j : SurfaceBasisLabel X,
    j = .hyperplane ∨ j = .point → i ≠ .point → anticanonicalCupMatrix X i j = 0 := by
  decide +kernel

/-- At plane degree zero, every raised positive-order column with input H or
point vanishes. The classical anticanonical cup product preserves their span. -/
theorem calibration_zero (n : ℕ) (c : X.Curve) (hc : X.planeDegree c = 0)
    (i j : SurfaceBasisLabel X) (hj : j = .hyperplane ∨ j = .point) :
    reconstructedCalibrationMatrix X (n + 1) c i j = 0 := by
  induction n generalizing c i j with
  | zero =>
    rw [reconstructedCalibrationMatrix]
    rcases hj with rfl | rfl
    · exact SurfaceGenusTwoBlowupPPrimary.firstCalibrationMatrix_hyperplane_eq_zero c hc i
    · exact SurfaceGenusTwoBlowupPPrimarySupport.firstCalibrationMatrix_point_eq_zero c hc i
  | succ n ih =>
    rw [reconstructedCalibrationMatrix]
    split
    · rfl
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply]
    suffices h : ∀ t ∈ X.positiveTailSplittings c,
        (anticanonicalPrimaryMatrix X t.1 * reconstructedCalibrationMatrix X (n+1) t.2) i j = 0 by
      rw [Finset.sum_eq_zero h, Finset.sum_eq_zero, sub_zero, smul_zero]
      intro k _
      by_cases hk : k = .point
      · rw [ih c hc i k (Or.inr hk), zero_mul]
      · rw [cup_support k j hj hk, mul_zero]
    intro t ht
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ih _ (split_degree hc ht) k j hj, mul_zero]

private theorem transfer (c : X.Curve) (hc : X.planeDegree c = 0) (n e : ℕ) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) c .hyperplane n e =
      RationalTerms.term 1 {oneMarkingKey c .hyperplane (n + e)} := by
  induction n generalizing e with
  | zero => rw [oneMarkingTerms, zero_add]
  | succ n ih =>
    rw [oneMarkingTerms, ih, Finset.sum_eq_zero, add_zero, Nat.succ_add, Nat.add_succ]
    intro t ht
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [calibration_zero n _ (split_degree hc ht) i _ (Or.inl rfl), RationalTerms.scale,
        if_pos rfl]

/-- The dimension-bounded component backend evaluates the original lower-genus vertices. -/
theorem bounded_vertex_eq :
    (CertifiedComponents.bounded X).vertex (fun _ ↦ 0) = constantVertex X := by
  rw [CertifiedComponents.vertex_eq, component_eq, SurfaceGenusTwoPositiveDivisorPairs.vertex_eq]
  funext g S inst h gamma k a
  exact eval_zero_vertexTerms X g S h gamma k a

private def graph (b : Bool) (i : Fin 10) : ℚ :=
  (boundaryTerm i).1.surfaceDecoratedEval X
    ((CertifiedComponents.bounded X).vertex (fun _ ↦ 0))
    (boundaryTerm i).2 (beta b) (fun _ ↦ degree b - 1) (fun _ ↦ .hyperplane)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
-- Each of the twenty contractions evaluates every effective split and inverse-metric label.
private theorem graph_zero (b : Bool) (i : Fin 10) : graph b i = 0 := by
  cases b <;> fin_cases i <;> decide +kernel

/-- The surviving one-marked ancestor is independent of the genus-two terminal table. -/
theorem main_zero (v : SurfaceAncestorKey X → ℚ) (b : Bool) :
    ancestorValue v (oneMarkingKey (beta b) .hyperplane (degree b + 1)) = 0 := by
  have h : degree b + 1 = (degree b - 1) + 2 := by cases b <;> decide
  rw [h, ancestorValue_oneMarking_square, oneMarkingSquareValue, ← bounded_vertex_eq]
  change ∑ i, boundary (boundaryIndex i) * graph b i = 0
  simp only [graph_zero, mul_zero, Finset.sum_const_zero]

/-- The dimension-compatible hyperplane singleton at the specified curve. -/
def request (b : Bool) : SurfaceQuery X := ⟨2, beta b, [⟨.hyperplane, degree b + 1⟩]⟩

open SurfaceGenusTwoBlowupDescendants in
/-- The ordinary mixed reconstruction vanishes at the original labelled query. -/
theorem accepted (b : Bool) : queryValue? 0 (request b) = some 0 := by
  have hd : X.planeDegree (beta b) = 0 := by cases b <;> decide +kernel
  rw [← queryValueWith?_eq_of_table 0 _ (SurfaceGenusTwoBlowupRecursion.values 0)
    (fun _ _ ↦ rfl) _ le_rfl, request, queryValueWith?_oneMarking, transfer _ hd, add_zero,
    RationalTerms.eval_term, Multiset.map_singleton, Multiset.prod_singleton, map_one, one_mul,
    ancestorValueWith, main_zero]

end AxiomaticGW.F1HigherExceptionalHyperplane

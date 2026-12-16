/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalAncestors
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1DoubleExceptionalOneMarking

/-! # Signed rational tails on the third and fourth exceptional multiples of F₁

A tail of degree d leaves multiplicity r on the main component. Its two possible
outputs are exceptional and point. The vanishing of the point ancestors is applied
only after the complete transfer has been checked, including its point coefficients.
-/

@[expose] public section
namespace AxiomaticGW.F1HigherExceptional
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open F1HigherExceptionalHyperplane (X degree beta)

/-- Unit, exceptional and point descendants at the dimension-compatible power. -/
def query (b : Bool) (j : Fin 3) : SurfaceQuery X :=
  ⟨2, beta b, [⟨state j, degree b + 2 - (state j).codimension⟩]⟩

/-- The ordinary values in the same order as the state vector. -/
def values (b : Bool) : Fin 3 → ℚ :=
  if b then ![1657/276480, 19/4608, 0] else ![-431/51840, -7/864, 0]

private def tailKey (r : Fin 4) (pt : Bool) : SurfaceAncestorKey X :=
  oneMarkingKey (X := X) ![r.val, 0] (if pt then .point else .exceptional 0)
    (if pt then r.val else r.val + 1)

private def tailValue (r : Fin 4) (pt : Bool) : ℚ :=
  if pt then 0 else ![-1/2880, -13/2880, 29/5760, -1/1152] r

private abbrev table : SurfaceGenusTwoBlowupOrder.State X → ℚ :=
  SurfaceGenusTwoBlowupRecursion.values 0

-- Reduce the finite low-power table and the full signed rational transfer.
set_option maxRecDepth 65536

private theorem tail_ancestors (r : Fin 4) (pt : Bool) :
    ancestorValueWith table (tailKey r pt) = tailValue r pt := by
  let v := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table
  fin_cases r
  · refine (ancestorValueWith_eq_of_table 0 2 BlowupF1FiberHReduction.boundary
      (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 0 pt) rfl
      (by cases pt <;> decide +kernel)).symm.trans ?_
    cases pt <;> decide +kernel
  · cases pt
    · exact (BlowupF1ExceptionalOneMarkingValues.exceptional_ancestors v).2.2
    · refine (ancestorValueWith_eq_of_table 0 2 BlowupF1FiberHReduction.boundary
        (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 1 true) rfl
        (by decide +kernel)).symm.trans ?_
      decide +kernel
  · cases pt
    · exact BlowupF1DoubleExceptionalOneMarking.main_ancestors v 2
    · exact BlowupF1DoubleExceptionalOneMarking.main_ancestors v 3
  · cases pt
    · exact main_ancestors v false 1
    · exact main_ancestors v false 2

/-- Exceptional and point output weights for each retained state and tail multiplicity. -/
def weights (j : Fin 3) (d : ℕ) : ℚ × ℚ :=
  match j, d with
  | 0, 1 => (-1, -2)
  | 0, 2 => (3/4, 1/2)
  | 0, 3 => (-11/36, -13/108)
  | 0, 4 => (25/288, 7/288)
  | 1, 1 => (-1, -1)
  | 1, 2 => (1/2, 1/4)
  | 1, 3 => (-1/6, -1/18)
  | 1, 4 => (1/24, 1/96)
  | _, _ => (0, 0)

/-- The four positive exceptional classes in this comparison. -/
def window : Finset X.Curve :=
  Finset.univ.image (fun i : Fin 4 ↦ ![i.val + 1, 0])

private theorem closed :
    ∀ c ∈ window, ∀ t ∈ X.positiveTailSplittings c, t.2 ∈ window := by
  decide +kernel

/-- Ordinary attaching matrices on the exceptional ray. The row records the
attaching state and the column the retained insertion. -/
def calibration (n : ℕ) (c : X.Curve) :
    Matrix (SurfaceBasisLabel X) (SurfaceBasisLabel X) ℚ := fun i j ↦
  let d := c 0
  if n + j.codimension = d + i.codimension then
    let w := match j with
      | .unit => weights 0 d
      | .exceptional _ => weights 1 d
      | _ => (0, 0)
    match i with
    | .exceptional _ => w.1
    | .point => w.2
    | _ => 0
  else 0

private theorem first : ∀ c ∈ window, ∀ i j, firstCalibrationMatrix X c i j =
    calibration 1 c i j := by decide +kernel

set_option maxHeartbeats 1200000 in
-- Check one step at a time so no matrix expands higher powers recursively.
private theorem next : ∀ n : Fin 5, ∀ c ∈ window, ∀ i j,
    ((X.effective.energy c : ℚ)⁻¹ •
      ((∑ t ∈ X.positiveTailSplittings c,
        anticanonicalPrimaryMatrix X t.1 * calibration (n.val+1) t.2) -
        calibration (n.val+1) c * anticanonicalCupMatrix X)) i j =
      calibration (n.val+2) c i j := by
  decide +kernel

/-- Through inverse-loop power six the full anticanonical recursion gives the
displayed coefficients at E, 2E, 3E and 4E. -/
theorem calibration_eq (n : ℕ) (hn : n < 6) (c : X.Curve) (hc : c ∈ window) :
    reconstructedCalibrationMatrix X (n+1) c = calibration (n+1) c := by
  induction n generalizing c with
  | zero => exact Matrix.ext (first c hc)
  | succ n ih =>
    have hp : n < 5 := by omega
    have hz : c ≠ 0 := (by decide +kernel : ∀ b ∈ window, b ≠ 0) c hc
    rw [reconstructedCalibrationMatrix, if_neg hz, ih (by omega) c hc]
    have h : (∑ t ∈ X.positiveTailSplittings c,
        anticanonicalPrimaryMatrix X t.1 * reconstructedCalibrationMatrix X (n+1) t.2) =
        ∑ t ∈ X.positiveTailSplittings c,
          anticanonicalPrimaryMatrix X t.1 * calibration (n+1) t.2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [ih (by omega) _ (closed c hc t ht)]
    rw [h]
    exact Matrix.ext (next ⟨n, hp⟩ c hc)

private theorem transfer (b : Bool) (a : SurfaceBasisLabel X) (n e : ℕ) (hn : n ≤ 6) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) (beta b) a n e =
      oneMarkingTerms calibration (beta b) a n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [oneMarkingTerms]
    rw [ih _ (by omega)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    have hc : beta b ∈ window := by cases b <;> decide +kernel
    rw [calibration_eq n (by omega) _ (closed _ hc t ht)]

private theorem transfer_terms (b : Bool) (j : Fin 3) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) (beta b) (state j)
      (degree b + 2 - (state j).codimension) 0 =
      RationalTerms.term 1 {oneMarkingKey (beta b) (state j)
        (degree b + 2 - (state j).codimension)} +
      ∑ r : Fin 4, (RationalTerms.term (weights j (degree b - r.val)).1 {tailKey r false} +
        RationalTerms.term (weights j (degree b - r.val)).2 {tailKey r true}) := by
  rw [transfer b _ _ _ (by cases b <;> fin_cases j <;> decide +kernel)]
  cases b <;> fin_cases j <;> decide +kernel

/-- The original mixed descendant evaluator, with the calibration applied before evaluation. -/
theorem accepted (b : Bool) (j : Fin 3) : queryValue? 0 (query b j) = some (values b j) := by
  have hm := main_ancestors (SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table) b j
  change ancestorValueWith table _ = _ at hm
  rw [← queryValueWith?_eq_of_table 0 _ table (fun _ _ ↦ rfl) _ le_rfl,
    query, queryValueWith?_oneMarking, transfer_terms]
  simp only [RationalTerms.eval_add, RationalTerms.eval_sum, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, Algebra.algebraMap_self_apply,
    one_mul, hm, tail_ancestors]
  cases b <;> fin_cases j <;> decide +kernel

end AxiomaticGW.F1HigherExceptional

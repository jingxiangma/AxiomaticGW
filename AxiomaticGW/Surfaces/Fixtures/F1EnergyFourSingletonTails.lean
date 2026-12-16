/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1EnergyFourSingletonParts
public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletons
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1DoubleExceptionalOneMarkingAncestors

/-! # The calibrated tails of the positive-plane singletons of energy four on F₁

At 2F, the main component has class F or zero. At H + E it can have class
H, 2E, F, E or zero. The effective curve coordinates distinguish the two
energy-two classes in both the calibration and the remaining ancestors.
-/

@[expose] public section
namespace AxiomaticGW.F1EnergyFourSingleton
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open F1PlaneLine (X line)
open BlowupF1FiberOneMarking (labels)
open BlowupF1FiberHReduction (fiber exceptional boundary)
open BlowupF1DoubleExceptionalOneMarking (doubleExceptional)

/-- Dimension-compatible queries in the order unit, H, E and point. -/
def requests (b : Bool) (j : Fin 4) : SurfaceQuery X :=
  ⟨2, beta b, [⟨labels j, 6 - (labels j).codimension⟩]⟩

private def position : SurfaceBasisLabel X → Fin 4
  | .unit => 0
  | .hyperplane => 1
  | .exceptional _ => 2
  | .point => 3

private def window : Finset X.Curve :=
  {exceptional, fiber, doubleExceptional, line, beta false, beta true}

private theorem closed : ∀ c ∈ window, ∀ t ∈ X.positiveTailSplittings c, t.2 ∈ window := by
  decide +kernel

/-- For each positive tail in the window, its coefficients by input and raised output.
Only the inverse-loop order forced by the degree equation can contribute. -/
private def weights (c : X.Curve) : Fin 4 → Fin 4 → ℚ :=
  if c = exceptional then fun j ↦ F1LineSingleton.weights j 0
  else if c = fiber then fun j ↦ F1LineSingleton.weights j 1
  else if c = line then fun j ↦ F1LineSingleton.weights j 2
  else if c = doubleExceptional then
    ![![0, 0, 3/4, 1/2], 0, ![0, 0, 1/2, 1/4], 0]
  else if c = beta false then
    ![![-5/4, -3/8, -3/8, 0], ![1/2, -1/2, 3/4, -3/8],
      ![1/2, 3/4, -1/2, 3/8], ![0, 1/2, -1/2, 1/4]]
  else if c = beta true then
    ![![-5/4, -3/4, -1/2, -3/4], 0, ![-1/2, -1/4, -1/4, -1/4], 0]
  else 0

private def calibration (n : ℕ) (c : X.Curve) :
    Matrix (SurfaceBasisLabel X) (SurfaceBasisLabel X) ℚ := fun i j ↦
  if n + j.codimension = X.effective.energy c + i.codimension then
    weights c (position j) (position i)
  else 0

-- Keep the full signed finite matrix and multiset reductions in the kernel.
set_option maxRecDepth 65536

private theorem first : ∀ b ∈ window, ∀ i j,
    firstCalibrationMatrix X b i j = calibration 1 b i j := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Check each successive order on a window closed under all effective splittings.
private theorem next (n : Fin 5) : ∀ b ∈ window, ∀ i j,
    ((X.effective.energy b : ℚ)⁻¹ •
      ((∑ t ∈ X.positiveTailSplittings b,
        anticanonicalPrimaryMatrix X t.1 * calibration (n.val+1) t.2) -
        calibration (n.val+1) b * anticanonicalCupMatrix X)) i j =
      calibration (n.val+2) b i j := by
  fin_cases n <;> decide +kernel

private theorem calibration_eq (n : ℕ) (hn : n < 6) (b : X.Curve) (hb : b ∈ window) :
    reconstructedCalibrationMatrix X (n+1) b = calibration (n+1) b := by
  induction n generalizing b with
  | zero => exact Matrix.ext (first b hb)
  | succ n ih =>
    have hp : n < 5 := by omega
    have hz : b ≠ 0 := (by decide +kernel : ∀ c ∈ window, c ≠ 0) b hb
    rw [reconstructedCalibrationMatrix, if_neg hz, ih (by omega) b hb]
    have h : (∑ t ∈ X.positiveTailSplittings b,
        anticanonicalPrimaryMatrix X t.1 * reconstructedCalibrationMatrix X (n+1) t.2) =
        ∑ t ∈ X.positiveTailSplittings b,
          anticanonicalPrimaryMatrix X t.1 * calibration (n+1) t.2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [ih (by omega) _ (closed b hb t ht)]
    rw [h]
    exact Matrix.ext (next ⟨n, hp⟩ b hb)

private theorem transfer (b : Bool) (a : SurfaceBasisLabel X) (n e : ℕ) (hn : n ≤ 6) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) (beta b) a n e =
      oneMarkingTerms calibration (beta b) a n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [oneMarkingTerms]
    rw [ih _ (by omega)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    have hb : beta b ∈ window := by cases b <;> decide +kernel
    rw [calibration_eq n (by omega) _ (closed _ hb t ht)]

private def mainCurve : Fin 5 → X.Curve := ![line, doubleExceptional, fiber, exceptional, 0]

private def tailKey (r : Fin 5) (i : Fin 4) : SurfaceAncestorKey X :=
  oneMarkingKey (mainCurve r) (labels i)
    (X.effective.energy (mainCurve r) + 2 - (labels i).codimension)

private def tailValues : Fin 5 → Fin 4 → ℚ :=
  ![F1LineSingleton.leading, BlowupF1DoubleExceptionalOneMarking.mainValues,
    BlowupF1FiberOneMarking.mainValues, ![1/240, 0, -13/2880, 0], ![7/720, -1/960, -1/2880, 0]]

private abbrev table : SurfaceGenusTwoBlowupOrder.State X → ℚ :=
  SurfaceGenusTwoBlowupRecursion.values 0

private theorem tail_ancestors (r : Fin 5) (i : Fin 4) :
    ancestorValueWith table (tailKey r i) = tailValues r i := by
  let v := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table
  fin_cases r
  · exact (F1LineSingleton.leading_eq v i).trans (F1LineSingleton.square i)
  · exact BlowupF1DoubleExceptionalOneMarking.main_ancestors v i
  · exact BlowupF1FiberOneMarking.main_ancestors v i
  · have h := BlowupF1ExceptionalOneMarkingValues.exceptional_ancestors v
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
    · refine (ancestorValueWith_eq_of_table 0 2 boundary
        (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 3 3) rfl
        (by decide +kernel)).symm.trans ?_
      decide +kernel
  · refine (ancestorValueWith_eq_of_table 0 2 boundary
      (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 4 i) rfl
      (by fin_cases i <;> decide +kernel)).symm.trans ?_
    fin_cases i
    · change SurfaceGenusTwo.ancestorValue _ (oneMarkingKey 0 .unit (0+2)) = _
      rw [ancestorValue_oneMarking_square]
      decide +kernel
    all_goals decide +kernel

private def coefficient (b : Bool) (r : Fin 5) : Fin 4 → Fin 4 → ℚ :=
  if b then weights (![exceptional, fiber, doubleExceptional, line, beta true] r)
  else if r = 2 then weights fiber else if r = 4 then weights (beta false) else 0

private theorem transfer_terms (b : Bool) (j : Fin 4) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) (beta b) (labels j)
      (6 - (labels j).codimension) 0 =
      RationalTerms.term 1 {oneMarkingKey (beta b) (labels j) (6 - (labels j).codimension)} +
      ∑ r : Fin 5, ∑ i : Fin 4, RationalTerms.term (coefficient b r j i) {tailKey r i} := by
  rw [transfer b _ _ _ (by fin_cases j <;> decide +kernel)]
  cases b <;> fin_cases j <;> decide +kernel

/-- All positive tails, including both ordered splittings involving 2E and F. -/
def tails (b : Bool) : Fin 4 → ℚ :=
  if b then ![83/11520, 0, 1/320, -1/1152] else ![25/1152, -21/1280, -29/3840, 13/2880]

/-- The original mixed query is the sum of the leading square and the signed tails. -/
theorem query_eq (b : Bool) (j : Fin 4) :
    queryValue? 0 (requests b j) = some
      ((∑ i, GenusTwoPsiSquare.boundary (GenusTwoPsiSquare.boundaryIndex i) * graph b j i) +
        tails b j) := by
  have hm := leading_eq (SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table) b j
  change ancestorValueWith table _ = _ at hm
  have ht : (∑ r : Fin 5, ∑ i : Fin 4, coefficient b r j i * tailValues r i) = tails b j := by
    cases b <;> fin_cases j <;> decide +kernel
  rw [← queryValueWith?_eq_of_table 0 _ table (fun _ _ ↦ rfl) _ le_rfl, requests,
    queryValueWith?_oneMarking, transfer_terms]
  simp only [RationalTerms.eval_add, RationalTerms.eval_sum, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, Algebra.algebraMap_self_apply,
    one_mul, hm, tail_ancestors, ht]

end AxiomaticGW.F1EnergyFourSingleton

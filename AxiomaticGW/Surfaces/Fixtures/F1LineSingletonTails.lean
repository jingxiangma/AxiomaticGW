/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.F1LineSingletonParts
public import AxiomaticGW.Surfaces.Fixtures.BlowupF1ExceptionalOneMarkingValues

/-! # All one-marked cotangent transfers at H = E + F on the first blowup

The three positive tails E, F and H leave the main component in F, E and 0,
respectively. The calibration uses the full class at each power. After the
ordinary degree constraint, there is at most one power for each output label.
-/

@[expose] public section
namespace AxiomaticGW.F1LineSingleton
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open F1PlaneLine (X line)
open BlowupF1FiberOneMarking (labels)
open BlowupF1FiberHReduction (fiber exceptional boundary)

/-- Dimension-compatible singleton queries in order unit, H, E and point. -/
def requests (j : Fin 4) : SurfaceQuery X := ⟨2, line, [⟨labels j, 5 - (labels j).codimension⟩]⟩

private def position : SurfaceBasisLabel X → Fin 4
  | .unit => 0
  | .hyperplane => 1
  | .exceptional _ => 2
  | .point => 3

/-- Input, tail class, then raised output in the order unit, H, E and point. -/
def weights : Fin 4 → Fin 3 → Fin 4 → ℚ :=
  ![![![0, 0, -1, -2], ![-1, -1, -1, 0], ![0, 0, 2, 3]],
    ![![0, 0, 0, 0], ![1, 0, 1, -1], ![-1, -2, 0, -3]],
    ![![0, 0, -1, -1], ![1, 1, 0, 1], ![-1, -2, 1, -2]],
    ![![0, 0, 0, 0], ![0, 1, -1, 1], ![1, 1, 0, 1]]]

private def window : Finset X.Curve := {exceptional, fiber, line}

private theorem closed : ∀ b ∈ window, ∀ t ∈ X.positiveTailSplittings b, t.2 ∈ window := by
  decide +kernel

private def calibration (n : ℕ) (b : X.Curve) :
    Matrix (SurfaceBasisLabel X) (SurfaceBasisLabel X) ℚ := fun i j ↦
  let r : Fin 3 := if b = exceptional then 0 else if b = fiber then 1 else 2
  if n + j.codimension = r.val + 1 + i.codimension then
    weights (position j) r (position i)
  else 0

-- The finite matrix and signed multiset computations retain all three full classes.
set_option maxRecDepth 65536

private theorem first : ∀ b ∈ window, ∀ i j,
    firstCalibrationMatrix X b i j = calibration 1 b i j := by decide +kernel

set_option maxHeartbeats 1600000 in
-- Verify the anticanonical recurrence one order at a time through order five.
private theorem next : ∀ n : Fin 4, ∀ b ∈ window, ∀ i j,
    ((X.effective.energy b : ℚ)⁻¹ •
      ((∑ t ∈ X.positiveTailSplittings b,
        anticanonicalPrimaryMatrix X t.1 * calibration (n.val+1) t.2) -
        calibration (n.val+1) b * anticanonicalCupMatrix X)) i j =
      calibration (n.val+2) b i j := by decide +kernel

private theorem calibration_eq (n : ℕ) (hn : n < 5) (b : X.Curve) (hb : b ∈ window) :
    reconstructedCalibrationMatrix X (n+1) b = calibration (n+1) b := by
  induction n generalizing b with
  | zero => exact Matrix.ext (first b hb)
  | succ n ih =>
    have hp : n < 4 := by omega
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

private theorem transfer (a : SurfaceBasisLabel X) (n e : ℕ) (hn : n ≤ 5) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) line a n e =
      oneMarkingTerms calibration line a n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [oneMarkingTerms]
    rw [ih _ (by omega)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    rw [calibration_eq n (by omega) _ (closed line (by decide +kernel) t ht)]

private def tailKey (r : Fin 3) (i : Fin 4) : SurfaceAncestorKey X :=
  oneMarkingKey (![fiber, exceptional, 0] r) (labels i) (4 - r.val - (labels i).codimension)

private def tailValues : Fin 3 → Fin 4 → ℚ :=
  ![BlowupF1FiberOneMarking.mainValues, ![1/240, 0, -13/2880, 0], ![7/720, -1/960, -1/2880, 0]]

private abbrev table : SurfaceGenusTwoBlowupOrder.State X → ℚ :=
  SurfaceGenusTwoBlowupRecursion.values 0

private theorem tail_ancestors (r : Fin 3) (i : Fin 4) :
    ancestorValueWith table (tailKey r i) = tailValues r i := by
  let v := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table
  fin_cases r
  · exact BlowupF1FiberOneMarking.main_ancestors v i
  · have h := BlowupF1ExceptionalOneMarkingValues.exceptional_ancestors v
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
    · refine (ancestorValueWith_eq_of_table 0 2 boundary
        (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 1 3) rfl
        (by decide +kernel)).symm.trans ?_
      decide +kernel
  · refine (ancestorValueWith_eq_of_table 0 2 boundary
      (fun s hs ↦ (BlowupF1FiberTable.values_eq s hs).symm) (tailKey 2 i) rfl
      (by fin_cases i <;> decide +kernel)).symm.trans ?_
    fin_cases i
    · change SurfaceGenusTwo.ancestorValue _ (oneMarkingKey 0 .unit (0+2)) = _
      rw [ancestorValue_oneMarking_square]
      decide +kernel
    all_goals decide +kernel

private theorem transfer_terms (j : Fin 4) :
    oneMarkingTerms (reconstructedCalibrationMatrix X) line (labels j)
      (5 - (labels j).codimension) 0 =
      RationalTerms.term 1 {oneMarkingKey line (labels j) (5 - (labels j).codimension)} +
      ∑ r : Fin 3, ∑ i : Fin 4, RationalTerms.term (weights j r i) {tailKey r i} := by
  rw [transfer _ _ _ (by fin_cases j <;> decide +kernel)]
  fin_cases j <;> decide +kernel

/-- The total rational-tail contribution, with the signed inverse pairing already applied. -/
def tails : Fin 4 → ℚ := ![19/2880, -23/2880, 23/2880, 19/1440]

/-- The full ordinary query reduces to the leading square and the checked tail contribution. -/
theorem query_eq (j : Fin 4) :
    queryValue? 0 (requests j) = some
      ((∑ i, GenusTwoPsiSquare.boundary (GenusTwoPsiSquare.boundaryIndex i) * graph j i) +
        tails j) := by
  have hm := leading_eq (SurfaceGenusTwoBlowupLowPsi.ancestorValueWith table) j
  change ancestorValueWith table _ = _ at hm
  have ht : (∑ r : Fin 3, ∑ i : Fin 4, weights j r i * tailValues r i) = tails j := by
    fin_cases j <;> decide +kernel
  rw [← queryValueWith?_eq_of_table 0 _ table (fun _ _ ↦ rfl) _ le_rfl, requests,
    queryValueWith?_oneMarking, transfer_terms]
  simp only [RationalTerms.eval_add, RationalTerms.eval_sum, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, Algebra.algebraMap_self_apply,
    one_mul, hm, tail_ancestors, ht]

end AxiomaticGW.F1LineSingleton

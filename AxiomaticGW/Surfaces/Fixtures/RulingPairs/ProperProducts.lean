/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperFrame
public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineTransfer
public import AxiomaticGW.Surfaces.Fixtures.GenusTwoPrimitiveDivisorProduct
public import AxiomaticGW.Surfaces.Fixtures.GenusTwoPositiveDivisorPairs

/-! # Proper cotangent products in the two ruling calibrations

The three degree-zero profiles have a first descendant of the unit and a first descendant of
a divisor. The other nine profiles have two divisor descendants at primitive curve degree.
Both charts use their actual exceptional divisor and the full curve class.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceGenusTwoPositiveDivisorPairs
open BlowupTwoDoubleLine (terminals terminals_eq)
open BlowupTwoRuling (X)

private abbrev base := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith terminals

private def absoluteDivisor : Fin 3 → SurfaceBasisLabel X :=
  ![.hyperplane, .exceptional 0, .exceptional 1]

private def chartIndex (i : Fin 2) : Fin 3 → Fin 3 := ![0, i.succ, i.rev.succ]

private def constantKey (k : Fin 3) : SurfaceAncestorKey X :=
  pairKey 0 ⟨.unit, 1⟩ ⟨absoluteDivisor k, 1⟩

private def constantSource (k : Fin 3) : Fin 25 → ℚ :=
  Fin.cases (productGraph (vertex base) 0 ![.unit, absoluteDivisor k] 0)
    (SurfaceGenusTwoDivisorProductLower.weighted 0 .unit (absoluteDivisor k))

private theorem constant_sum (k : Fin 3) :
    ancestorValueWith terminals (constantKey k) = ∑ g, constantSource k g := by
  change ancestorValue base _ = _
  have h : ancestorValue base (constantKey k) =
      ∑ g, productGraph (productVertex base) 0 ![.unit, absoluteDivisor k] g := by
    fin_cases k
    all_goals
      exact ancestorValue_twoMarking_product base _ rfl (by decide +kernel) (by decide +kernel)
        (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  refine h.trans (Finset.sum_congr rfl fun g _ ↦ ?_)
  refine Fin.cases ?_ (fun r ↦ ?_) g
  · change _ = productGraph (vertex base) _ _ _
    rw [vertex_eq]
  · exact (SurfaceGenusTwoDivisorProductLower.weighted_eq base 0 .unit (absoluteDivisor k) r).symm

/-- Exact ancestor values in the order of the twelve product profiles of the proper frame. -/
def productValues : Fin 12 → ℚ :=
  ![-1/320, -1/960, -1/960, 0, 0, 0, 1/144, 0, 0, 1/144, 1/144, 1/144]

private def constantValue (k : Fin 3) : ℚ := if k = 0 then -1/320 else -1/960

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
-- Only the rational-tail graph survives the twenty-five contractions in degree zero.
private theorem constant_sources (k : Fin 3) (g : Fin 25) :
    constantSource k g = if g = 0 then constantValue k else 0 := by
  fin_cases k <;> fin_cases g <;> decide +kernel

private theorem constant_values (i : Fin 2) (k : Fin 3) :
    ancestorValueWith terminals (properKey i (productIndex (k.castAdd 9))) =
      productValues (k.castAdd 9) := by
  have h : properKey i (productIndex (k.castAdd 9)) = constantKey (chartIndex i k) := by
    fin_cases i <;> fin_cases k <;> decide +kernel
  rw [h, constant_sum]
  refine (Finset.sum_congr rfl (fun g _ ↦ constant_sources (chartIndex i k) g)).trans ?_
  fin_cases i <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 1600000 in
-- Compare both ruling charts across the nine positive-degree products and their node corrections.
private theorem primitive_values (i : Fin 2) (k : Fin 9) :
    ancestorValueWith terminals (properKey i (productIndex (Fin.natAdd 3 k))) =
      productValues (Fin.natAdd 3 k) := by
  let j := productIndex (Fin.natAdd 3 k)
  let beta := tailCurve i j
  let a := (tailFirst i j).label
  let b := (tailSecond i j).label
  have he : X.effective.energy beta = 1 := by fin_cases i <;> fin_cases k <;> decide +kernel
  have ha : a.codimension = 1 := by fin_cases i <;> fin_cases k <;> decide +kernel
  have hb : b.codimension = 1 := by fin_cases i <;> fin_cases k <;> decide +kernel
  have hp : SurfaceGenusTwoBlowupRecursion.values 0 (beta, .point) = 0 := by
    rw [← terminals_eq]
    fin_cases i <;> fin_cases k <;> decide +kernel
  have h := Option.some.inj ((queryValue?_firstDivisorPair 0 beta he a b ha hb).symm.trans
    (queryValue?_primitiveDivisorProduct 0 beta he a b ha hb))
  rw [hp, mul_zero, add_zero] at h
  have hkey : properKey i j = pairKey beta ⟨a, 1⟩ ⟨b, 1⟩ := by
    fin_cases i <;> fin_cases k <;> decide +kernel
  change ancestorValueWith terminals (properKey i j) = _
  rw [hkey, ancestorValueWith_eq_of_table 0 1 terminals (fun s _ ↦ terminals_eq s) _ rfl he.le, h]
  fin_cases i <;> fin_cases k <;> decide +kernel

/-- Every proper first-power product on each ruling, retaining its curve and both insertions. -/
theorem proper_product_values (i : Fin 2) (r : Fin 12) :
    ancestorValueWith terminals (properKey i (productIndex r)) = productValues r :=
  Fin.addCases (m := 3) (n := 9) (constant_values i) (primitive_values i) r

end AxiomaticGW.BlowupTwoRulingInterior

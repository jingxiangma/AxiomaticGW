/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.DimensionSources
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperLow
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SharedProperSquares

/-! # Unit–point ruling descendants with three cotangent powers

The profiles are τ₃(1), pt and τ₂(1), τ₁(pt), in either order on either ruling.
Only the second profile receives a proper-class correction, from two constant-curve ancestors.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoRulingInterior.UnitPoint
open SurfaceGenusTwoBlowupDescendants
open BlowupTwoDoubleLine (terminals)
open BlowupTwoRuling (label)

/-- When the unit is raised it carries all three powers. Otherwise the point carries one. -/
def query (i : Fin 2) (raisedUnit raisedFirst : Bool) :=
  request i (if raisedUnit then .unit else .point) (if raisedUnit then .point else .unit)
    raisedFirst

private def shape (raisedUnit : Bool) : Fin 21 := if raisedUnit then 4 else 20

private def signed (raisedUnit : Bool) : Fin 11 → ℚ :=
  if raisedUnit then ![0, 155/50544, 35/25272, 23/56160, 0, 0, 0, 0, 0, 0, 0]
  else ![0, 155/16848, 35/8424, 23/18720, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
-- Verify the complete signed contraction at all eleven original graphs in both marking profiles.
private theorem signed_parts (i : Fin 2) (raisedUnit : Bool) (g : Fin 11) :
    FullSquares.dimensionPart i (shape raisedUnit) g = signed raisedUnit g := by
  fin_cases i <;> cases raisedUnit <;> fin_cases g <;> decide +kernel

private theorem full (i : Fin 2) (raisedUnit : Bool) :
    ancestorValueWith terminals (FullSquares.key i (shape raisedUnit)) =
      if raisedUnit then 7/1440 else 7/480 := by
  rw [FullSquares.sum_parts]
  simp_rw [← FullSquares.dimensionPart_eq, signed_parts]
  cases raisedUnit <;> decide +kernel

private theorem constant_H (i : Fin 2) : ancestorValueWith terminals (properKey i 9) = -1/960 :=
  SharedSquares.line_values i 0

private theorem constant_E (i : Fin 2) : ancestorValueWith terminals (properKey i 19) = -1/2880 :=
  SharedSquares.line_values i 2

/-- The calibrated unit–point values, independent of the order of the two markings. -/
def value (raisedUnit : Bool) : ℚ := if raisedUnit then 7/1440 else 1/72

/-- The original mixed evaluator returns the exact number for each of the eight ordered queries. -/
theorem accepted (i : Fin 2) (raisedUnit raisedFirst : Bool) :
    queryValue? 0 (query i raisedUnit raisedFirst) = some (value raisedUnit) := by
  cases raisedUnit
  · change queryValue? 0 (request i (label i 4) (label i 0) raisedFirst) = _
    rw [query_eq]
    have h : coefficients 4 0 = [(-1, lowIndex 0), (1, 9), (-1, 19), (-1, lowIndex 14),
        (1, lowIndex 15), (1, lowIndex 16), (-1, lowIndex 21)] := by decide +kernel
    rw [h, show leading i 4 0 = FullSquares.key i (shape false) from rfl, full i false]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, proper_low_values,
      constant_H, constant_E, mul_zero, zero_add, add_zero]
    decide +kernel
  · change queryValue? 0 (request i (label i 0) (label i 4) raisedFirst) = _
    rw [query_eq]
    have h : coefficients 0 4 = [(-2, lowIndex 1), (1, lowIndex 5), (-1, lowIndex 13),
        (-2, lowIndex 17), (-1, lowIndex 18), (1, lowIndex 19), (1, lowIndex 20),
        (-2, lowIndex 22), (-1, lowIndex 24)] := by decide +kernel
    rw [h, show leading i 0 4 = FullSquares.key i (shape true) from rfl, full i true]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, proper_low_values,
      mul_zero, add_zero]
    rfl

end AxiomaticGW.BlowupTwoRulingInterior.UnitPoint

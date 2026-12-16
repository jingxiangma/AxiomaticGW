/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationSewingFrame
public import AxiomaticGW.GKM.Fixtures.IncomingCalibrationOperatorsData

/-! # Checking the incoming equivariant S-operators before specialization

The stored operators are independent inputs to this check. We raise the
attaching index of the paired two-point data with the accepted inverse
metric and compare all entries at the six primitive curve classes and
inverse-loop powers one through three. This checks the algebraic convention.
Identifying the paired data with geometric invariants is a separate input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.IncomingCalibrationOperators

open EquivariantCoefficients Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator state)
open IncomingCalibrationOperatorsData

/-- Basis order used for the submitted output and input coordinates. -/
def labels : (X : SurfaceTarget) → Index X → SurfaceBasisLabel X
  | .plane => Plane.labels
  | .hirzebruchOne => OneBlowup.labels
  | .blowupTwo => TwoBlowups.labels

/-- Class, inverse-loop power and retained cotangent exponent from the reports. -/
def sourceRequest : (X : SurfaceTarget) → Fin 3 → Direction X → X.Curve × ℕ × ℕ
  | .plane => Plane.request
  | .hirzebruchOne => OneBlowup.request
  | .blowupTwo => TwoBlowups.request

theorem labels_eq (X : SurfaceTarget) : labels X = state X := by
  cases X <;> rfl

theorem request_binding (X : SurfaceTarget) (m : Fin 3) (dir : Direction X) :
    sourceRequest X m dir = (generator X dir, m.val + 1, m.val) := by
  revert m dir
  cases X <;> decide +kernel

/-- Incoming `operator_equivariant` in the exact two-character coefficient field. -/
def operator : (X : SurfaceTarget) → Fin 3 → Direction X →
    Matrix (Index X) (Index X) Coefficient
  | .plane => Plane.operator x y
  | .hirzebruchOne => OneBlowup.operator x y
  | .blowupTwo => TwoBlowups.operator x y

set_option maxHeartbeats 1000000 in
-- Expand each sparse inverse-metric row once, then check all 27 entries.
private theorem checkPlane (m : Fin 3) (dir : Fin 1) :
    Plane.operator x y m dir =
      CalibrationSewingData.Plane.inverseMetric x y *
        EquivariantCalibrationData.Plane.paired x y m dir := by
  funext i j
  fin_cases i <;>
    simp +decide only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      CalibrationSewingData.Plane.inverseMetric, CalibrationSewingData.Plane.metricIndex,
      CalibrationSewingData.Plane.value, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.reduceSucc, one_mul, zero_mul, add_zero]
  all_goals
    fin_cases m <;> fin_cases dir <;> fin_cases j <;>
      simp +decide only [Plane.operator, EquivariantCalibrationData.Plane.paired,
        EquivariantCalibrationData.Plane.poly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, one_mul, mul_zero, zero_add, add_zero] <;> ring

set_option maxHeartbeats 2500000 in
-- Expand each sparse inverse-metric row once, then check all 96 entries.
private theorem checkOneBlowup (m : Fin 3) (dir : Fin 2) :
    OneBlowup.operator x y m dir =
      CalibrationSewingData.OneBlowup.inverseMetric x y *
        EquivariantCalibrationData.OneBlowup.paired x y m dir := by
  funext i j
  fin_cases i <;>
    simp +decide only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      CalibrationSewingData.OneBlowup.inverseMetric, CalibrationSewingData.OneBlowup.metricIndex,
      CalibrationSewingData.OneBlowup.value, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.reduceSucc, one_mul, zero_mul, add_zero, zero_add]
  all_goals
    fin_cases m <;> fin_cases dir <;> fin_cases j <;>
      simp +decide only [OneBlowup.operator, EquivariantCalibrationData.OneBlowup.paired,
        EquivariantCalibrationData.OneBlowup.poly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, one_mul, mul_zero, zero_add, add_zero] <;> ring

set_option maxHeartbeats 5000000 in
-- Expand each sparse inverse-metric row once, then check all 225 entries.
private theorem checkTwoBlowups (m : Fin 3) (dir : Fin 3) :
    TwoBlowups.operator x y m dir =
      CalibrationSewingData.TwoBlowups.inverseMetric x y *
        EquivariantCalibrationData.TwoBlowups.paired x y m dir := by
  funext i j
  fin_cases i <;>
    simp +decide only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      CalibrationSewingData.TwoBlowups.inverseMetric, CalibrationSewingData.TwoBlowups.metricIndex,
      CalibrationSewingData.TwoBlowups.value, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.reduceSucc, one_mul, zero_mul, add_zero, zero_add]
  all_goals
    fin_cases m <;> fin_cases dir <;> fin_cases j <;>
      simp +decide only [TwoBlowups.operator, EquivariantCalibrationData.TwoBlowups.paired,
        EquivariantCalibrationData.TwoBlowups.poly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, one_mul, mul_zero, zero_add, add_zero] <;> ring

/-- Raising the attaching index recovers exactly the submitted operator.
The statement is equivariant and includes zero entries. -/
theorem operator_eq (X : SurfaceTarget) (m : Fin 3) (dir : Direction X) :
    operator X m dir = SemisimpleCalibration.raised X m dir := by
  rw [SemisimpleCalibration.raised, CalibrationSewing.metric_eq]
  cases X
  · exact checkPlane m dir
  · exact checkOneBlowup m dir
  · exact checkTwoBlowups m dir

end AxiomaticGW.GKM.IncomingCalibrationOperators

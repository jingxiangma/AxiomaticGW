/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationTripleFrame

/-! # Symplectic sewing for the class (1,1,1) on the two-point blowup

At orders two and three we include each orientation of the three
complementary curve pairs, with the sign determined by the inverse-loop
power on the left. All calculations take place in the character field.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.CalibrationTriple
open EquivariantCoefficients Matrix

set_option maxHeartbeats 8000000 in
-- Reduce each row of the sparse inverse metric before splitting the fifteen operator cases.
/-- The input and output matrix conventions agree on both sides of every cut. -/
theorem raised (i : Fin 15) :
    operator i = (EquivariantCalibrationReplay.tables X).inverseMetric * paired i := by
  rw [CalibrationSewing.metric_eq]
  change CalibrationTripleData.operator x y i =
    CalibrationSewingData.TwoBlowups.inverseMetric x y * CalibrationTripleData.paired x y i
  funext a b
  fin_cases a <;>
    simp +decide only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      CalibrationSewingData.TwoBlowups.inverseMetric, CalibrationSewingData.TwoBlowups.metricIndex,
      CalibrationSewingData.TwoBlowups.value, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.reduceSucc, one_mul, zero_mul, add_zero, zero_add]
  all_goals
    fin_cases i <;> fin_cases b <;>
      simp +decide only [CalibrationTripleData.operator, CalibrationTripleData.paired,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_mul, mul_zero,
        zero_add, add_zero] <;> ring

set_option maxHeartbeats 10000000 in
-- Keep the ordered matrix products intact until both the loop and curve indices are fixed.
/-- Both source endpoints cancel the six or twelve signed positive contributions. -/
theorem sewing (b : Bool) :
    paired (endpoint b) + ((-1 : Coefficient)^power b) • (paired (endpoint b)).transpose +
      ((cuts b).map weight).sum = 0 := by
  funext i j
  cases b <;>
    simp +decide only [endpoint, power, cuts, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, weight,
      key, CalibrationTripleData.key, Matrix.cons_val,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc]
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp +decide only [paired, operator, CalibrationTripleData.paired,
        CalibrationTripleData.operator, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero] <;> ring

end AxiomaticGW.GKM.CalibrationTriple

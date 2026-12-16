/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationSewingFrame
public import AxiomaticGW.GKM.Fixtures.GeneratorImportedCalibration

/-! # Two-point operators through energy two on the first blowup

Use the full equivariant matrices. The primary at twice the exceptional
curve is zero. The next two operators are nonzero and their rows are
raised with the same inverse metric as in the sewing law.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open CalibrationSewing (endpoint)
open CalibrationSewingData.OneBlowup (doublePrimary doubleRaised doubleRequest)
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne

/-- The three archived rows have the requested full curve and the order
one above the cotangent power. The last two agree with the sewing requests. -/
theorem double_request :
    (∀ k : Fin 3, doubleRequest k = (![2, 0], k.val + 1)) ∧
    doubleRequest 1 = CalibrationSewing.sourceRequest X 2 ∧
    doubleRequest 2 = CalibrationSewing.sourceRequest X 3 := by
  decide +kernel

/-- Paired coefficients at twice the exceptional class. Index the rows by
the attaching state and columns by the state at the retained marking. -/
def doublePaired : Fin 3 → Matrix (Fin 4) (Fin 4) Coefficient :=
  ![doublePrimary x y, endpoint X 2, endpoint X 3]

/-- The equivariant primary vanishes, but the next two coefficients do not. -/
theorem double_entries :
    doublePaired 0 = 0 ∧ doublePaired 1 2 2 = -1/2 ∧
      doublePaired 2 0 2 = 1/4 ∧ doublePaired 2 2 0 = -3/4 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
-- Expand the inverse-metric product at all 48 ordered entries in the two dictionaries.
/-- Raising the attaching state recovers every entry of the independently
stored operator before ordinary specialization. -/
theorem double_raise (k : Fin 3) :
    (tables X).inverseMetric * doublePaired k = doubleRaised x y k := by
  rw [CalibrationSewing.metric_eq]
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, CalibrationSewing.metricInverse,
      CalibrationSewingData.OneBlowup.inverseMetric, CalibrationSewingData.OneBlowup.metricIndex,
      CalibrationSewingData.OneBlowup.value, CalibrationSewingData.OneBlowup.paired,
      CalibrationSewingData.OneBlowup.endpointIndex, doublePaired, endpoint,
      doublePrimary, doubleRaised, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

/-- The generator calibration extended at twice the exceptional curve
through Taylor order three. Higher coefficients there are padding. -/
def calibration : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient)
  | 0, b => GeneratorProjection.calibration X 0 b
  | k + 1, b => if b = ![2, 0] then
      if hk : k < 3 then (doubleRaised x y ⟨k, hk⟩).mulVecLin else 0
    else GeneratorProjection.calibration X (k+1) b

/-- The extension preserves every order at the exceptional curve and the ruling. -/
theorem calibration_generator (k : ℕ) (d : Fin 2) :
    calibration k (generator X d) = GeneratorProjection.calibration X k (generator X d) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : ∀ j : Fin 2, generator X j ≠ ![2, 0] := by decide +kernel
    rw [calibration, if_neg (h d)]

/-- Each basis column is exactly the recorded equivariant column. -/
theorem calibration_double (k : Fin 3) (i j : Fin 4) :
    calibration (k.val + 1) ![2, 0] (Pi.single j 1) i = doubleRaised x y k i j := by
  rw [calibration, if_pos rfl, dif_pos k.isLt, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

variable {C : StableCurveCohomology Coefficient}
    (F : FixedPointClassInput (accepted X) (X).effective C)

/-- Lowering the operator with the imported pairing returns the native
paired coefficient at the same two ordered states. -/
theorem calibration_double_lower (k : Fin 3) (i j : Fin 4) :
    F.inBasis.pairing.form (Pi.single i 1)
      (calibration (k.val + 1) ![2, 0] (Pi.single j 1)) = doublePaired k i j := by
  have row : F.inBasis.pairing.form (Pi.single i 1) =
      (LinearMap.proj i).comp (tables X).metric.mulVecLin := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro r
    simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      mulVecLin_apply, mulVec_single_one, col_apply] using F.metric_inBasis i r
  rw [row, calibration, if_pos rfl, dif_pos k.isLt, LinearMap.comp_apply,
    LinearMap.proj_apply, mulVecLin_apply, mulVecLin_apply, ← double_raise k,
    mulVec_mulVec, ← Matrix.mul_assoc, (accepted X).metric_mul_inverse, Matrix.one_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]

end AxiomaticGW.GKM.HirzebruchTwoWindow

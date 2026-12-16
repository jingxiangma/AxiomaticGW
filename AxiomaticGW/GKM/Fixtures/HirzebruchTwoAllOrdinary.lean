/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllRecurrence
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrdinary
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst

/-! # Ordinary limit of the full energy-two inverse loop

Apply the anticanonical recurrence after the fixed loci have been added.
This avoids evaluating singular summands at the origin. The interior
product of two primitive tails specializes in the same ordered basis.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix SurfaceDescendant
open SmallQuantumGeneratorComparison (generator state)
open PrimitiveEllipticAllPowers
  (cup_specializes column_specializes const_specializes specialize_sub)
open PrimitivePacketTails (stateEquiv)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

private theorem double_entry (n : ℕ) (i j : Fin 4) :
    doubleOperator (n+1) i j = (2 : Coefficient)⁻¹ *
      (((∑ k, cup X i k * doubleOperator n k j) +
        ∑ k, exceptionalOperator 0 i k * exceptionalOperator n k j) -
        ∑ k, doubleOperator n i k * cup X k j) := by
  have h := congrFun (congrFun (double_recurrence n) i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply] at h
  rw [← sub_add_eq_add_sub, ← h, inv_mul_cancel_left₀ (by norm_num : (2 : Coefficient) ≠ 0)]

/-- Every raised double-cover entry is regular with ordinary value the
inverse-loop coefficient at the full exceptional double class. -/
theorem doubleOperator_specializes (n : ℕ) (i j : Fin 4) :
    Specializes (doubleOperator n i j)
      (reconstructedCalibrationMatrix X (n+1) β (state X i) (state X j)) := by
  induction n generalizing i j with
  | zero =>
    have h := double_specializes 0 i j
    change Specializes (calibration (0+1) β (Pi.single j 1) i) _ at h
    rw [← allCalibration_eq 1 (by decide), allCalibration_double] at h
    exact h
  | succ n ih =>
    have half : Specializes (2 : Coefficient)⁻¹ (2 : ℚ)⁻¹ := by
      simpa only [Rat.cast_inv, Rat.cast_ofNat] using const_specializes (2 : ℚ)⁻¹
    have hp (m : ℕ) (r s : Fin 4) :
        Specializes (exceptionalOperator m r s)
          (reconstructedCalibrationMatrix X (m+1) ε (state X r) (state X s)) := by
      rw [← show generator X 0 = ε by decide +kernel]
      exact column_specializes X 0 m s r
    have hn : (0, β) ∉ ({(ε, ε)} : Finset ((X).Curve × (X).Curve)) := by decide
    rw [double_entry, reconstructedCalibrationMatrix, if_neg (by decide),
      SurfaceTarget.positiveTailSplittings_eq, double_positive, Finset.sum_insert hn,
      Finset.sum_singleton, anticanonicalPrimaryMatrix, if_pos rfl, anticanonicalPrimaryMatrix,
      if_neg (by decide), show (X).effective.energy β = 2 by decide +kernel,
      show (X).effective.energy ε = 1 by decide +kernel, Nat.cast_one, one_smul, Nat.cast_ofNat,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← (stateEquiv X).sum_comp,
      ← (stateEquiv X).sum_comp, ← (stateEquiv X).sum_comp]
    apply half.mul
    apply specialize_sub
    · exact (Specializes.sum _ _ _ fun k _ ↦ (cup_specializes X i k).mul (ih k j)).add
        (Specializes.sum _ _ _ fun k _ ↦ (hp 0 i k).mul (hp n k j))
    · exact Specializes.sum _ _ _ fun k _ ↦ (ih i k).mul (cup_specializes X k j)

/-- Every positive class and every positive Taylor order of the extended
calibration agree with ordinary reconstruction on the same curve. -/
theorem allCalibration_specializes (k : ℕ) (hk : 0 < k)
    (b : (X).Curve) (hb : b ∈ (X).effective.bounded 2) (hn : b ≠ 0) (i j : Fin 4) :
    Specializes (allCalibration k b (Pi.single j 1) i)
      (reconstructedCalibrationMatrix X k b (state X i) (state X j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have support : (X).effective.bounded 2 =
      {0, generator X 0, generator X 1, β} := by
    rw [← (X).bounded_eq]
    decide +kernel
  rw [support, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
  have gen (d : Fin 2) :
      Specializes (allCalibration (n+1) (generator X d) (Pi.single j 1) i)
        (reconstructedCalibrationMatrix X (n+1) (generator X d) (state X i) (state X j)) := by
    rw [allCalibration_generator, GeneratorProjection.calibration_column]
    exact column_specializes X d n j i
  rcases hb.resolve_left hn with rfl | rfl | rfl
  · exact gen 0
  · exact gen 1
  · rw [allCalibration_double]
    exact doubleOperator_specializes n i j

end AxiomaticGW.GKM.HirzebruchTwoWindow

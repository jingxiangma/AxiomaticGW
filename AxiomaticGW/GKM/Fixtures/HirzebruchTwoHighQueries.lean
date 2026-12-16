/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst
import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization

/-! # The ordinary one-marked elliptic double above the dimension bound

For the exceptional double, the two positive tail splittings involve both
the simple and the double exceptional curve. Their ordinary calibration
matrices vanish simultaneously from order five. At most one cotangent
power survives on the stabilized one-pointed elliptic curve.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open SurfaceDescendant
open SmallQuantumGeneratorComparison (state)
open PrimitiveEllipticAllPowers (terminal transfer_zero)
open GenusOnePsi (stableArity)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

private theorem calibration_zero (k : ℕ) :
    reconstructedCalibrationMatrix X (k+5) ε = 0 ∧
      reconstructedCalibrationMatrix X (k+5) β = 0 := by
  induction k with
  | zero =>
    constructor <;> funext i j <;> revert i j <;> decide +kernel
  | succ k ih =>
    have hs : (X).effective.positiveTailSplittings ε = {(0, ε)} := by
      rw [← show SmallQuantumGeneratorComparison.generator X 0 = ε by decide +kernel,
        PrimitiveElliptic.tail_splittings]
    have hn : (0, β) ∉ ({(ε, ε)} : Finset ((X).Curve × (X).Curve)) := by decide
    rw [show k.succ+5 = k+4+2 by omega]
    constructor
    · rw [reconstructedCalibrationMatrix, if_neg (by decide),
        SurfaceTarget.positiveTailSplittings_eq, hs, Finset.sum_singleton,
        show k+4+1 = k+5 by omega, ih.1, mul_zero, zero_mul, sub_zero, smul_zero]
    · rw [reconstructedCalibrationMatrix, if_neg (by decide),
        SurfaceTarget.positiveTailSplittings_eq, double_positive, Finset.sum_insert hn,
        Finset.sum_singleton, show k+4+1 = k+5 by omega, ih.1, ih.2, mul_zero, mul_zero,
        zero_mul, add_zero, sub_zero, smul_zero]

/-- The independent genus-one evaluator vanishes at every cotangent
power from four onwards, for each original basis state. -/
theorem high_query (j : Fin 4) (n : ℕ) :
    SurfaceGenusOne.queryValue? (⟨1, β, [⟨state X j, n+4⟩]⟩ : SurfaceQuery X) = some 0 := by
  match n with
  | 0 | 1 => fin_cases j <;> decide +kernel
  | k+2 =>
    -- Transfer twice. The uncut term is over dimension and both cuts use
    -- calibrations at orders k+5 or k+6.
    have mixed (d : Fin 1 → ℕ) (a : Fin 1 → SurfaceBasisLabel X) :
        mixedAncestorTerms 1 (Fin 1) stableArity (List.finRange 1) β d 0 a =
          transferMark 0 (terminal X) (d 0) β 0 a := by rfl
    change some (RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
        (mixedAncestorTerms 1 (Fin 1) stableArity (List.finRange 1) β _ 0 _)) = _
    rw [mixed]
    change some (RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
        (transferMark 0 (terminal X) (k+4+2) β 0 _)) = _
    have hn : (0, β) ∉ ({(ε, ε)} : Finset ((X).Curve × (X).Curve)) := by decide
    rw [transferMark, transferMark, RationalTerms.eval_add, RationalTerms.eval_add,
      transfer_zero X _ _ _ _ (by decide), zero_add, SurfaceTarget.positiveTailSplittings_eq,
      double_positive]
    simp only [Finset.sum_insert hn, Finset.sum_singleton, RationalTerms.eval_add,
      RationalTerms.eval_sum, RationalTerms.eval_scale,
      show k+4+1 = k+5 by omega, show k+5+1 = k.succ+5 by omega,
      (calibration_zero k).1, (calibration_zero k).2,
      (calibration_zero k.succ).1, (calibration_zero k.succ).2,
      Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow

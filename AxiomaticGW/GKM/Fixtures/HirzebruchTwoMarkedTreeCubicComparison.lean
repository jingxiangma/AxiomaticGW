/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeCubicTotal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryCubicTotal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicWeights

/-! # Combining tree and boundary coefficients of the cubic class

The two locus types share the wall denominator. Compare the remaining
numerators in the raw forty-nine-column frame before integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubicComparison

open EquivariantCoefficients
open HirzebruchTwoMarkedTreeCubicTotal
open HirzebruchTwoMarkedTreeCubic (kappaTwoDivisor psiPush kappaPush push psiTarget kappaTargets)
open HirzebruchTwoMarkedTreeQuadratic (psiColumn kappaColumn)
open GenusTwoClassicalCubicRows (triple cubic)
open HodgeBoundarySquareRows (half)

private theorem numerators (r s t : Coefficient) (h : 207360 * x * y * r + 180 * s = t) :
    r / (x - y) ^ 6 + s / (1152 * x * y * (x - y) ^ 6) =
      t / (207360 * x * y * (x - y) ^ 6) := by
  rw [← h]
  field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 9000000 in
-- The 49 rational identities use the ordered insertion tables.
/-- Equality of the complete fixed-locus weights with the symmetric table. -/
theorem weights_eq (a : Fin 4 → Coefficient) (d : Fin 49) :
    HirzebruchTwoMarkedTreeCubicTotal.combined a d +
      HirzebruchTwoMarkedBoundaryCubicTotal.combined a d =
      HirzebruchTwoMarkedCubicWeights.weights a d := by
  dsimp only [combined, HirzebruchTwoMarkedBoundaryCubicTotal.combined,
    HirzebruchTwoMarkedCubicWeights.weights]
  apply numerators
  simp +decide only [classicalSum, power, Fin.isValue, neg_add_rev, neg_mul, pow_one, linearSum,
    psiPush, push, half, one_div, psiTarget, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, mul_ite, mul_one, mul_zero, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Sum.inl.injEq, Rat.cast_zero, ite_self, Matrix.cons_val_succ, Rat.cast_inv, Rat.cast_ofNat,
    Rat.cast_div, Rat.cast_neg, Rat.cast_one, reduceCtorEq, ↓reduceIte, Finset.univ_unique,
    Fin.default_eq_zero, Matrix.cons_val_fin_one, Finset.sum_ite_irrel, Finset.sum_const,
    Finset.card_singleton, one_smul, zero_add, kappaPush, kappaTargets,
    quadraticSum, kappaTwoDivisor, Pi.add_apply, Pi.single_apply, kappaColumn, one_mul, zero_mul,
    Finset.sum_singleton, psiColumn, flagSum, η, Nat.succ_eq_add_one, Nat.reduceAdd]
  fin_cases d <;> simp +decide [triple, cubic] <;> norm_num <;>
    field_simp [x_ne_zero, y_ne_zero] <;> ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubicComparison

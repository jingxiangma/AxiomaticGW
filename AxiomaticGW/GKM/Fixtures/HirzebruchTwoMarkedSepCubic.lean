/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicTop
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepQuadraticWeights
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights

/-! # Cubic comparison of all six marked separating fixed loci

The unmarked elliptic side is one-dimensional. Its quadratic part
vanishes before gluing, leaving two products in the convolution.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicWeights

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (Geometry)
open HirzebruchTwoWindow (wallWeight)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedTreeWeights (diagonal_near)
open HirzebruchTwoMarkedSepQuadraticWeights (diagonal_far hodge_zero hodge_one marked unmarked)
open HirzebruchTwoMarkedSepCubicDivisors (cross_eq)
open HirzebruchTwoMarkedSepCubicTop (top_eq center_eq)
open HirzebruchTwoMarkedBoundaryHigher (layers hodge times flag leaf hodge_eq flag_eq leaf_eq)
open HirzebruchTwoMarkedExpansion (twist)
open HirzebruchTwoMarkedNodeLayers (piece product)
open HirzebruchTwoMarkedFlags (pole)
open HirzebruchTwoMarkedEllipticFlags (series)
open LoopSeparatingGysin (unmarkedStable markedStable)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}

local notation "B" => Option (Fin 0)
local notation "b" => unmarkedStable

private theorem dimension (x : C.H 1 B) : piece 2 x = 0 := by
  apply C.eq_zero_of_dimension_lt 1 _ b 2
  · exact (DirectSum.decompose (C.H 1 B).degree x 2).property
  · decide

private theorem right_zero (i : Fin 4) (w : Coefficientˣ) :
    times (hodge N i b) (flag P b none w) 2 = 0 := by
  simpa only [product, hodge_eq, flag_eq, times] using
    dimension (twist N i b * pole P b none w)

private theorem leaf_zero (i : Fin 4) (w : Coefficientˣ) :
    times (hodge N i b) (leaf P U b w) 2 = 0 := by
  simpa only [product, hodge_eq, leaf_eq, times] using
    dimension (twist N i b * series U P b w)

variable {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P) (G : Geometry U S N P)

local notation "Z" => A 2 (Fin 1)

include L G

set_option maxHeartbeats 500000 in
-- Expand the six convolutions together, including the products of localized coefficients.

/-- Slots 7–12 in the marked cubic frame, prior to multiplication by graph
constants and insertion factors. -/
theorem cubic (r : Bool) (i : Fin 6) :
    layers P U S N r 2 (i.castAdd 2) =
      ∑ j, coeff r i j • (Z).map (basis (columns j)) := by
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  have hn := diagonal_near r
  unfold near at hn
  have hhalf : ((wallWeight r : Coefficient) / 2)⁻¹ = 2 * (wallWeight r : Coefficient)⁻¹ :=
    by rw [inv_div, div_eq_mul_inv]
  have labels : ∀ j : Fin 6, j.castAdd 2 = (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 8) j := by decide
  rw [labels i]
  fin_cases i <;>
    simp only [layers, coeff, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      zero_add, Nat.reduceAdd, right_zero, leaf_zero, TensorProduct.tmul_zero, map_zero,
      Pi.add_apply, add_smul, Finset.sum_add_distrib, cross_eq L G, top_eq L G, center_eq L G,
      zero_smul, add_zero]
  all_goals
    simp only [times, leaf, flag, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceIte, one_ne_zero, zero_ne_one, pow_zero, pow_one, hodge_zero, hodge_one,
      hn, diagonal_far, one_smul, mul_one, one_mul, marked G, unmarked G, Units.val_neg,
      Units.val_mk0, inv_neg, hhalf]
    simp only [hodge, Nat.reduceEqDiff, ↓reduceIte, smul_zero, sub_zero,
      mul_comm (P.psi 1 _ markedStable none) (P.kappa U 1 _ markedStable 1),
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, add_zero,
      zero_add, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', map_add, map_smul]
    module

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicWeights

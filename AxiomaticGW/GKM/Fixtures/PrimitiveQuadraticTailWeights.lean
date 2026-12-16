/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTailTrace
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDivisorWeights

/-! # Rational-tail coefficient of the two-marked elliptic packet

The projected inverse metric raises the rational vertex. Its two marked
inputs then form a single product at the opposite end of the edge.
Subtracting this from the translation removes the diagonal loop.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow.PairDivisor

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalEllipticTwoFrame (stable psi tail)
open GiventalNovikovGraphAction GiventalNovikovEdge GiventalNodeFactorization
open GiventalNovikovJet (quadraticLoop)
open BlowupQuantumIdempotents (Index)
open TautologicalStratum QuadraticContraction

variable (X : SurfaceTarget) (d : Fin (count X)) (j l : Index X)

/-- The labelled bridge uses rational symmetry factors in the finite-energy algebra. -/
local instance pairTailAlgebra : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

local notation "π" => project X.effective (bound X)

private theorem tail_weight :
    weight X d j l tail =
      (extract X Coefficient (∑ i, ∑ k, seriesLoop X i k *
        (forwardSeries X k j * forwardSeries X k l))).snd d := by
  have cancel (i : Index X) : π (seriesNorm X i) * π (seriesInverseNorm X i) = 1 :=
    (mul_comm _ _).trans (reciprocal X i)
  rw [weight, GiventalNovikovFrame.Certified.surfaceTermWeight, tail,
    GiventalGraphAction.Factors.stratumCoefficient_relabel,
    bridge_coefficient _ (by decide), bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply,
    vertex_empty, pow_one, pow_zero, cancel, edge_zero, leg_zero, inputs, mulVec_single_one,
    col_apply]
  let f := ∑ i, ∑ k, seriesLoop X i k * (forwardSeries X k j * forwardSeries X k l)
  refine (congrArg (coeffAt ⟨curve X d, curve_mem X d⟩) ?_).trans (coeffAt_project _ f)
  simp only [f, projectedLoop, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change π (seriesLoop X i k) * π (seriesInverseNorm X k) *
      (π (seriesNorm X k) * (π (forwardSeries X k j) * π (forwardSeries X k l))) = _
  rw [mul_assoc, ← mul_assoc (π (seriesInverseNorm X k)), reciprocal, one_mul]

/-- Comparing the translation with the rational tail takes a difference
of products. The zero-curve Bernoulli loop is diagonal and drops out. -/
theorem translation_tail :
    weight X d j l (kappaGenerator 1 _ stable 1) - weight X d j l tail =
      ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X (direction X d) i k *
        ((request X).restrictions i j * (request X).restrictions i l -
         (request X).restrictions k j * (request X).restrictions k l) := by
  rw [tail_weight, weight, kappaGenerator,
    GiventalNovikovFrame.Certified.surface_kappa_divisor_weight_of_loop _ _ _ _ (by decide)]
  simp only [pow_one, inputs, mulVec_single_one, col_apply, quadraticLoop, Fin.prod_univ_two,
    cons_val_zero, cons_val_one]
  change (extract X Coefficient (∑ i, seriesNorm X i * seriesInverseNorm X i *
    (∑ k, seriesLoop X i k) * (forwardSeries X i j * forwardSeries X i l))).snd d - _ = _
  simp only [map_sum, map_mul, cancel_norm, one_mul, Finset.sum_mul, TrivSqZeroExt.snd_sum,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Pi.sub_apply, ← TrivSqZeroExt.snd_sub, ← mul_sub]
  by_cases he : i = k
  · subst k
    simp only [sub_self, mul_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]
  · simp only [TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul,
      smul_eq_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, loop_zero, state_zero,
      extract_loop, diagonal_apply_ne _ he, zero_mul, zero_add, PrimitiveElliptic.linear,
      Matrix.add_apply, add_zero]
    exact mul_comm _ _

/-- The two inverse legs, translation and rational tail leave the product
of the two endpoint differences in the moving frame. -/
theorem tail_sum :
    weight X d j l (kappaGenerator 1 _ stable 1) +
      weight X d j l (psi 0) + weight X d j l (psi 1) + weight X d j l tail =
    EllipticPairTailTrace.value X (direction X d)
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  have h := congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (translation_leg X d j l 0) (translation_leg X d j l 1))
    (translation_tail X d j l)
  simp only [sub_zero, sub_self, cons_val_zero, cons_val_one, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib] at h
  rw [EllipticPairTailTrace.value]
  simp only [col_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end AxiomaticGW.GKM.PrimitiveNovikovWindow.PairDivisor

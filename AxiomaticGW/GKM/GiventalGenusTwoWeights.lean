/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoFrame
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.GiventalUnitBoundary
public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Moving weights of the four lower unmarked strata

Both ordered node divisors have automorphism order two. The row sum
of the first loop coefficient determines the translation, and its
column sum controls the separating orbit.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization GiventalUnitBoundary
open GiventalGraphAction (Factors translation_zero translation_single_one)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "π" => project D E

open TautologicalStratum

variable (a : Fin 0 → ι → NovikovSeries D K)

private theorem vertex (i : ι) :
    (factors c).vertex i 1 0 = 1 := by
  simp only [factors, translation_zero, pow_one, mul_one, mul_comm (π (g i)),
    (laws c).reciprocal]

include c in
omit [Algebra ℚ K] in
private theorem norm_square (i : ι) : π (g i) * π (h i) ^ 2 = π (h i) := by
  rw [sq, ← mul_assoc, mul_comm (π (g i)), (laws c).reciprocal, one_mul]

theorem unit_weight :
    (factors c).stratumCoefficient unit a = ∑ i, π (h i) := by
  have hd : GiventalGraphAction.kappaDegree 0 + ∑ _ : Fin 0, (0 : ℕ) ≤ n := by
    simp only [GiventalGraphAction.kappaDegree, Finsupp.sum_zero_index,
      Finset.sum_const_zero, zero_add, Nat.zero_le]
  rw [unit, fundamental, corolla_coefficient _ _ _ _ _ hd]
  simp only [factors, translation_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    norm_square c]

include hn

theorem kappa_weight :
    (factors c).stratumCoefficient kappa a =
      ∑ i, π (h i) * ∑ j, π (R 1 i j) := by
  have hd : GiventalGraphAction.kappaDegree (Finsupp.single 1 1) +
      ∑ _ : Fin 0, (0 : ℕ) ≤ n := by
    rw [GiventalGraphAction.kappaDegree, Finsupp.sum_single_index (by simp only [mul_zero]),
      PNat.one_coe, one_mul, Finset.sum_const_zero, add_zero]
    omega
  rw [kappa, kappaGenerator, corolla_coefficient _ _ _ _ _ hd]
  simp only [factors, translation_single_one, translation_two c (by omega),
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, norm_square c]

theorem irr_weight :
    (factors c).stratumCoefficient irr a =
      (∑ i, π (h i) * π (R 1 i i)) * algebraMap ℚ _ (2 : ℚ)⁻¹ := by
  rw [irr, loop_coefficient _ (by omega), mul_comm]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, vertex c,
    mul_one, edge_eq_bivector c, bivector, map_mul]

theorem sep_weight :
    (factors c).stratumCoefficient sep a =
      (∑ i, π (h i) * ∑ j, π (R 1 j i)) * algebraMap ℚ _ (2 : ℚ)⁻¹ := by
  rw [sep, Factors.stratumCoefficient_relabel, bridge_coefficient _ (by omega),
    bridge_automorphisms, if_pos (by decide), Nat.cast_ofNat, mul_comm]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, vertex c, mul_one, edge_eq_bivector c,
    bivector, map_mul, Finset.mul_sum]

end AxiomaticGW.GKM.GiventalGenusTwoBoundary

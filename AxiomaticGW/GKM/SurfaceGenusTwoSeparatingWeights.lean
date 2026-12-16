/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceEllipticTailCut

/-! # Elliptic flag weights for the genus-two separating boundary

The unique marking on the component is the flag at the node. Its idempotent
selects a row of the unit translation and a column of the inverse leg.
The ordered loop contributes half the diagonal entry before realization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoSeparating
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalUnitBoundary GiventalNodeFactorization GiventalEllipticTwoFrame
open GiventalGraphAction (Factors kappaDegree)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}

/-- The top coefficient of the one-point elliptic component on idempotent
`i`, normalized by its cotangent class. -/
def elliptic (L : Matrix ι ι K) (i : ι) : K :=
  (∑ j, L i j) - (∑ j, L j i) + 12 * L i i

variable [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 1 ≤ n) (a : Fin 0 → ι → NovikovSeries D K) (i : ι)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation:arg "W " x:arg => Factors.stratumCoefficient (factors c) x (insertFlag i a)

private theorem flag_zero (j : ι) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem unit_vertex (j : ι) : (factors c).vertex j 1 0 = 1 := by
  simp only [factors, GiventalGraphAction.translation_zero, pow_one, mul_one]
  exact (mul_comm ..).trans ((laws c).reciprocal j)

/-- The fundamental coefficient is independent of the idempotent. -/
theorem fundamental_weight : W (fundamental 1 _ handleStable) = 1 := by
  simp only [Factors.fundamental_coefficient, unit_vertex, Fintype.prod_option, insertFlag,
    Option.elim'_none, Finset.univ_eq_empty, Finset.prod_empty, flag_zero, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

include hn

private theorem kappa_weight :
    W (kappaGenerator 1 _ handleStable 1) = ∑ j, project D E (R 1 i j) := by
  have hd : kappaDegree (Finsupp.single 1 1) + ∑ _ : Option (Fin 0), (0 : ℕ) ≤ n := by
    simpa only [kappaDegree, Finsupp.sum_single_index, mul_zero, PNat.one_coe, mul_one,
      Finset.sum_const_zero, add_zero] using hn
  rw [kappaGenerator, corolla_coefficient _ _ _ _ _ hd]
  simp only [Fintype.prod_option, insertFlag, Option.elim'_none, Finset.univ_eq_empty,
    Finset.prod_empty, flag_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [factors, translation_kappa_one, translation_two c hn, pow_one]
  rw [mul_comm (project D E (g i)), (laws c).reciprocal, one_mul]

private theorem psi_weight :
    W (oneVertex 1 _ handleStable 0 (Pi.single none 1)) = -(∑ j, project D E (R 1 j i)) := by
  have hd : kappaDegree 0 + ∑ s : Option (Fin 0), (Pi.single none 1 : _ → ℕ) s ≤ n := by
    simpa only [kappaDegree, Finsupp.sum_zero_index, Finset.sum_pi_single', Finset.mem_univ,
      if_true, zero_add] using hn
  rw [corolla_coefficient _ _ _ _ _ hd]
  simp only [Fintype.prod_option, insertFlag, Option.elim'_none, Finset.univ_eq_empty,
    Finset.prod_empty, unit_vertex, one_mul, mul_one, leg_one c hn,
    Pi.single_apply, apply_ite (project D E), map_one, map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_neg_distrib]

private theorem loop_weight :
    W (loop (StableArity.double_option_iff.mpr handleStable)).stratum =
      algebraMap ℚ _ (2 : ℚ)⁻¹ * project D E (R 1 i i) := by
  rw [loop_coefficient _ hn]
  simp only [Fintype.prod_option, insertFlag, Option.elim'_none, Finset.univ_eq_empty,
    Finset.prod_empty, flag_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, edge_eq_bivector, bivector, map_mul]
  simp only [factors, GiventalGraphAction.translation_zero, pow_zero, mul_one]
  rw [mul_right_comm, (laws c).reciprocal, one_mul]

/-- The class relations κ₁ = ψ and ordered loop = 24ψ select this combination
of the three actual divisor weights in the bounded Novikov ring. -/
theorem elliptic_weight :
    W (kappaGenerator 1 _ handleStable 1) +
      W (oneVertex 1 _ handleStable 0 (Pi.single none 1)) +
      (24 : ℕ) • W (loop (StableArity.double_option_iff.mpr handleStable)).stratum =
      elliptic ((R 1).map (project D E)) i := by
  rw [kappa_weight c hn, psi_weight c hn, loop_weight c hn, elliptic, ← sub_eq_add_neg]
  simp only [Matrix.map_apply]
  have half : (24 : Coefficients D K E) * algebraMap ℚ _ (2 : ℚ)⁻¹ = 12 := by
    simpa only [map_mul, map_ofNat] using
      congrArg (algebraMap ℚ (Coefficients D K E)) (by norm_num : (24 : ℚ) * 2⁻¹ = 12)
  rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, half]

end AxiomaticGW.GKM.GiventalGenusTwoSeparating

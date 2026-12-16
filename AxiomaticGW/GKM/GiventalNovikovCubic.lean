/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovQuadratic

/-! # Order-three jets over an energy quotient

The new metric equation is `gC + QᵀgL = LᵀgQ + Cᵀg`. The fourth unit
coefficient is computed using all ordered products in the Novikov ring.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovJet

open Matrix

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype I] [DecidableEq I] (D : EffectiveCurveMonoid B)
    (L Q C : Matrix I I (NovikovSeries D K))

/-- A normalized cubic extension of the quadratic loop. -/
def cubicLoop : ℕ → Matrix I I (NovikovSeries D K)
  | 3 => C
  | n => quadraticLoop D L Q n

/-- The quartic coefficient follows from the three preceding loop coefficients. -/
def cubicTranslation : ℕ → I → NovikovSeries D K
  | 4 => (C - Q * L - L * (Q - L * L)) *ᵥ 1
  | n => quadraticTranslation D L Q n

omit [DecidableEq B] in
private theorem gram_three (g : I → NovikovSeries D K) (b : B) (i j : I) :
    gramCoeff D g (cubicLoop D L Q C) 3 b i j =
      NovikovSeries.coeff D b ((g i * C i j + ∑ k, Q k i * g k * L k j) -
        ((∑ k, L k i * g k * Q k j) + C j i * g j)) := by
  have triple (x y z : NovikovSeries D K) :
      (∑ p ∈ D.splittings b, productCoeff D x y p.1 * z p.2) =
        NovikovSeries.coeff D b (x * y * z) := rfl
  simp only [gramCoeff, triple, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub, cubicLoop, quadraticLoop, pow_zero, pow_one, neg_sq, one_pow,
    show (-1 : K) ^ 3 = -1 by ring, one_mul, neg_one_mul, Matrix.one_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, apply_ite (NovikovSeries.coeff D b), map_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, map_sub, map_add, map_sum,
    Finset.sum_neg_distrib]
  abel

/-- Lift a quadratic certificate by checking just the cubic moving metric equation. -/
theorem certified_cubic (E : ℕ) (g h : I → NovikovSeries D K)
    (c : Certified D E 2 g h (quadraticLoop D L Q) (quadraticTranslation D L Q))
    (hc : ∀ i j, Ideal.Quotient.mk (energyIdeal D E) (g i * C i j + ∑ k, Q k i * g k * L k j) =
      Ideal.Quotient.mk (energyIdeal D E) ((∑ k, L k i * g k * Q k j) + C j i * g j)) :
    Certified D E 3 g h (cubicLoop D L Q C) (cubicTranslation D L Q C) := by
  refine ⟨c.inverseMetric, c.normalized, ?_, ?_⟩
  · intro n b hb i j
    fin_cases n
    · exact c.symplectic 0 b hb i j
    · exact c.symplectic 1 b hb i j
    · exact c.symplectic 2 b hb i j
    · change gramCoeff D g (cubicLoop D L Q C) 3 b i j = 0
      rw [gram_three, map_sub, sub_eq_zero]
      exact (quotient_eq_iff D E _ _).mp (hc i j) b hb
  · intro n b hb i
    have prod (A : Matrix I I (NovikovSeries D K)) (v : I → NovikovSeries D K) :
        (∑ j, productCoeff D (A i j) (v j) b) = NovikovSeries.coeff D b ((A *ᵥ v) i) := by
      simp only [productCoeff_eq, mulVec, dotProduct, map_sum]
    have row (A : Matrix I I (NovikovSeries D K)) :
        NovikovSeries.coeff D b ((A *ᵥ 1) i) = ∑ j, A i j b := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, map_sum, NovikovSeries.coeff_apply]
    fin_cases n
    · exact c.flatUnit 0 b hb i
    · exact c.flatUnit 1 b hb i
    · exact c.flatUnit 2 b hb i
    all_goals
      simp only [translationCoeff, prod,
        translationRhs, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
        cubicLoop, quadraticLoop, cubicTranslation, quadraticTranslation, mulVec_zero,
        one_mul, mulVec_mulVec, sub_mulVec, mulVec_sub, mul_sub, Pi.sub_apply, Pi.zero_apply,
        map_zero,
        map_sub, zero_add, add_zero, row, Nat.succ_ne_zero, false_and, if_false, sub_zero]
      abel

end AxiomaticGW.GKM.GiventalNovikovJet

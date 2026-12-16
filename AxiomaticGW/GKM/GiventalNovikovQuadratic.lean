/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovLinear

/-! # Second Taylor jets over an energy quotient

For the loop `1 + Lz + Qz²`, the second metric equation is
`gQ + Qᵀg = LᵀgL` with diagonal moving norm `g`. The translated unit
has cubic coefficient `(Q - L²)1`, including all effective splittings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovJet
open Matrix
variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype I] [DecidableEq I] (D : EffectiveCurveMonoid B)

/-- Coefficient representatives for a normalized loop through Taylor order two. -/
def quadraticLoop (L Q : Matrix I I (NovikovSeries D K)) : ℕ → Matrix I I (NovikovSeries D K)
  | 0 => 1
  | 1 => L
  | 2 => Q
  | _ + 3 => 0

/-- The translation through degree three solving `RT = z(R1 - 1)`. -/
def quadraticTranslation (L Q : Matrix I I (NovikovSeries D K)) : ℕ → I → NovikovSeries D K
  | 2 => L *ᵥ 1
  | 3 => (Q - L * L) *ᵥ 1
  | _ => 0

omit [DecidableEq B] [DecidableEq I] in
private theorem translation_apply (R : ℕ → Matrix I I (NovikovSeries D K))
    (T : ℕ → I → NovikovSeries D K) (n : ℕ) (b : B) (i : I) :
    translationCoeff D R T n b i =
      ∑ a ∈ Finset.range (n + 1), NovikovSeries.coeff D b ((R a *ᵥ T (n - a)) i) := by
  simp only [translationCoeff, productCoeff_eq, mulVec, dotProduct, map_sum]

omit [DecidableEq B] in
private theorem gram_two (g : I → NovikovSeries D K) (L Q : Matrix I I (NovikovSeries D K))
    (b : B) (i j : I) :
    gramCoeff D g (quadraticLoop D L Q) 2 b i j =
      NovikovSeries.coeff D b (g i * Q i j + Q j i * g j - ∑ k, L k i * g k * L k j) := by
  have triple (f g h : NovikovSeries D K) :
      (∑ s ∈ D.splittings b, productCoeff D f g s.1 * h s.2) =
        NovikovSeries.coeff D b (f * g * h) := rfl
  simp only [gramCoeff, triple, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub, quadraticLoop, pow_zero, pow_one, neg_sq, one_pow, one_mul, neg_one_mul,
    Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero, apply_ite (NovikovSeries.coeff D b),
    map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, map_sub, map_add, map_sum,
    Finset.sum_neg_distrib]
  abel

/-- Inverse norms and the first two metric equations certify the loop and flat unit. -/
theorem certified_quadratic (E : ℕ) (g h : I → NovikovSeries D K)
    (L Q : Matrix I I (NovikovSeries D K))
    (hi : ∀ i, Ideal.Quotient.mk (energyIdeal D E) (g i * h i) = 1)
    (hs : ∀ i j, Ideal.Quotient.mk (energyIdeal D E) (g i * L i j) =
        Ideal.Quotient.mk (energyIdeal D E) (L j i * g j))
    (hq : ∀ i j, Ideal.Quotient.mk (energyIdeal D E) (g i * Q i j + Q j i * g j) =
        Ideal.Quotient.mk (energyIdeal D E) (∑ k, L k i * g k * L k j)) :
    Certified D E 2 g h (quadraticLoop D L Q) (quadraticTranslation D L Q) := by
  have c := certified_linear D E g h L hi hs
  refine ⟨c.inverseMetric, c.normalized, ?_, ?_⟩
  · intro n b hb i j
    fin_cases n
    · exact c.symplectic 0 b hb i j
    · exact c.symplectic 1 b hb i j
    · change gramCoeff D g (quadraticLoop D L Q) 2 b i j = 0
      rw [gram_two, map_sub, sub_eq_zero]
      exact (quotient_eq_iff D E _ _).mp (hq i j) b hb
  · intro n b hb i
    have row (A : Matrix I I (NovikovSeries D K)) :
        NovikovSeries.coeff D b ((A *ᵥ 1) i) = ∑ j, A i j b := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, map_sum, NovikovSeries.coeff_apply]
    fin_cases n
    · exact c.flatUnit 0 b hb i
    · exact c.flatUnit 1 b hb i
    all_goals
      simp only [translation_apply, translationRhs, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.reduceSub, quadraticLoop, quadraticTranslation, mulVec_zero, one_mulVec, mulVec_mulVec,
        sub_mulVec, Pi.sub_apply, Pi.zero_apply, map_zero, map_sub, zero_add, add_zero,
        sub_add_cancel, row, one_mul, Nat.succ_ne_zero, false_and, if_false, sub_zero]

end AxiomaticGW.GKM.GiventalNovikovJet

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovJet

/-! # First Taylor jets over an energy quotient

A normalized linear loop is symplectic to first order exactly when its linear
coefficient is self-adjoint for the moving norm. Its flat-unit translation
begins in degree two with the row sum of that same coefficient. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovJet
open Matrix
variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype I] [DecidableEq I] (D : EffectiveCurveMonoid B)

/-- Coefficient representatives for a normalized loop through Taylor order one. -/
def linearLoop (L : Matrix I I (NovikovSeries D K)) : ℕ → Matrix I I (NovikovSeries D K)
  | 0 => 1
  | 1 => L
  | _ + 2 => 0

/-- The first potentially nonzero translation coefficient is at order two. -/
def linearTranslation (L : Matrix I I (NovikovSeries D K)) : ℕ → I → NovikovSeries D K
  | 2 => L *ᵥ 1
  | _ => 0

omit [DecidableEq B] in
private theorem triple_apply (f g h : NovikovSeries D K) (b : B) :
    (∑ s ∈ D.splittings b, productCoeff D f g s.1 * h s.2) = (f*g*h) b := rfl

omit [DecidableEq B] in
private theorem series_zero (b : B) : (0 : NovikovSeries D K) b = 0 := rfl

omit [DecidableEq B] [DecidableEq I] in
private theorem series_sum (f : I → NovikovSeries D K) (b : B) :
    (∑ i, f i) b = ∑ i, f i b := map_sum (NovikovSeries.coeff D b) f _

omit [DecidableEq B] [CommRing K] in
private theorem series_ite (p : Prop) [Decidable p] (f g : NovikovSeries D K) (b : B) :
    (if p then f else g) b = if p then f b else g b := by split <;> rfl

/-- Quotient metric invertibility and self-adjointness certify the finite jet. -/
theorem certified_linear (E : ℕ) (g h : I → NovikovSeries D K) (L : Matrix I I (NovikovSeries D K))
    (hi : ∀ i, Ideal.Quotient.mk (energyIdeal D E) (g i * h i) = 1)
    (hs : ∀ i j, Ideal.Quotient.mk (energyIdeal D E) (g i * L i j) =
        Ideal.Quotient.mk (energyIdeal D E) (L j i * g j)) :
    Certified D E 1 g h (linearLoop D L) (linearTranslation D L) := by
  constructor
  · intro b hb i
    have e := (quotient_eq_iff D E (g i * h i) 1).mp (by simpa only [map_one] using hi i) b hb
    simpa only [productCoeff_eq, NovikovSeries.coeff_apply, coeff_one] using e
  · intro b hb i j
    by_cases h : i = j
    · subst j
      simp only [linearLoop, Matrix.one_apply_eq, and_true, coeff_one]
    · simp only [linearLoop, Matrix.one_apply_ne h, h, and_false, if_false]
      rfl
  · intro n b hb i j
    have e := (quotient_eq_iff D E (g i * L i j) (L j i * g j)).mp (hs i j) b hb
    fin_cases n <;> by_cases hij : i = j <;>
      simp [hij, gramCoeff, triple_apply, linearLoop, Finset.sum_range_succ, Matrix.one_apply,
        ite_mul, mul_ite, series_ite, series_zero, e, eq_comm, mul_comm (g j) (L j j)]
  · intro n b hb i
    fin_cases n <;>
      simp [translationCoeff, translationRhs, productCoeff_eq, NovikovSeries.coeff_apply,
        linearLoop, linearTranslation,
        Finset.sum_range_succ, Matrix.one_apply, ite_mul, series_ite,
        mulVec, dotProduct, coeff_one, series_zero, series_sum]

end AxiomaticGW.GKM.GiventalNovikovJet

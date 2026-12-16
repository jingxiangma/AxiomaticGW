/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovEdge
public import AxiomaticGW.GKM.GiventalMetricInverse

/-! # The actual inverse legs of a positive Novikov graph

Every extension of a submitted matrix in the finite-energy ring has the same
inverse-loop leg and edge numerator through the checked powers.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNovikovEdge

open Matrix PowerSeries
open GiventalNovikovJet (Certified)
open GiventalJet (matrixCoeff)
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
variable {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K}

theorem normalized (c : Certified D E N g h R T) : (R 0).map (project D E) = 1 := by
  funext i j
  rw [Matrix.map_apply, show project D E (R 0 i j) =
    project D E ((1 : Matrix ι ι (NovikovSeries D K)) i j) from c.quotient_laws.2.1 i j]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply_eq, map_one]
  · simp only [Matrix.one_apply_ne hij, map_zero]

/-- Over the possibly nonreduced quotient, the signed leg coefficient is the coefficient
of the genuine inverse matrix of every extension of the submitted positive loop. -/
theorem inverseLeg_eq_inverse (c : Certified D E N g h R T)
    (F : Matrix ι ι (PowerSeries (Coefficients D K E)))
    (hF : ∀ n ≤ N, matrixCoeff F n = (R n).map (project D E))
    (p : ℕ) (hp : p ≤ N) (i j : ι) :
    inverseLeg D E g h R p i j = coeff p (F⁻¹ i j) :=
  ((laws c).inverseCoeff F ((hF 0 (Nat.zero_le _)).trans (normalized c)) hF p hp i j).symm

/-- Dividing the transported inverse-metric difference by the flag sum computes
the certified Novikov sewing coefficient, including all mixed effective splittings. -/
theorem division_eq_inverse (c : Certified D E N g h R T)
    (F : Matrix ι ι (PowerSeries (Coefficients D K E)))
    (hF : ∀ n ≤ N, matrixCoeff F n = (R n).map (project D E))
    (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    coeff q (coeff p (GiventalMetricEdge.flagSum (Coefficients D K E) *
      PowerSeries.mk (fun a ↦ PowerSeries.mk (fun b ↦ edge D E g h R a b i j)))) =
        (if p + q = 0 ∧ i = j then project D E (h i) else 0) -
          ∑ k, coeff p (F⁻¹ i k) * project D E (h k) * coeff q (F⁻¹ j k) :=
  (division c p q hd i j).trans ((laws c).numerator_eq_inverse F
    ((hF 0 (Nat.zero_le _)).trans (normalized c)) hF p q hd i j)

end AxiomaticGW.GKM.GiventalNovikovEdge

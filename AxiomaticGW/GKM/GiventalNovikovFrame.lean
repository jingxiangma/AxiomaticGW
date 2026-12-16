/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovGraphAction
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Moving quantum projectors in a finite Novikov window

The columns of the forward matrix are the ordered surface basis in the
idempotent coordinates. The surface metric and unit are independent input.
Matrix products retain the full curve convolution, including for the inverse.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame
open Matrix GiventalNovikovJet GiventalNovikovEdge
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] (D : EffectiveCurveMonoid B) (E : ℕ)

/-- Entry of a matrix product in one specified curve class. -/
def mulCoeff (P Q : Matrix ι ι (NovikovSeries D K)) (β : B) (i j : ι) : K :=
  ∑ k, productCoeff D (P i k) (Q k j) β

/-- Entry of the pullback of the diagonal moving metric. -/
def metricCoeff (g : ι → NovikovSeries D K) (P : Matrix ι ι (NovikovSeries D K))
    (β : B) (i j : ι) : K :=
  ∑ k, ∑ s ∈ D.splittings β, productCoeff D (P k i) (g k) s.1 * P k j s.2

/-- Exact inverse transformations, unit and surface pairing throughout the energy window. -/
structure Certified (g : ι → NovikovSeries D K) (P Q eta : Matrix ι ι (NovikovSeries D K))
    (u : ι → NovikovSeries D K) : Prop where
  /-- Pulling the inverse basis forward gives the identity on idempotents. -/
  forwardInverse : ∀ β ∈ D.bounded E, ∀ i j, mulCoeff D P Q β i j =
    if β = 0 ∧ i = j then 1 else 0
  /-- Returning the forward basis gives the identity on surface states. -/
  inverseForward : ∀ β ∈ D.bounded E, ∀ i j, mulCoeff D Q P β i j =
    if β = 0 ∧ i = j then 1 else 0
  /-- Every ordered idempotent coordinate of the flat unit is one. -/
  unit : ∀ β ∈ D.bounded E, ∀ i, (∑ j, productCoeff D (P i j) (u j) β) =
    if β = 0 then 1 else 0
  /-- The diagonal idempotent norms recover the submitted surface metric. -/
  metric : ∀ β ∈ D.bounded E, ∀ i j, metricCoeff D g P β i j = eta i j β

variable {D E} {P Q eta : Matrix ι ι (NovikovSeries D K)} {g u : ι → NovikovSeries D K}

private theorem coeff_one (β : B) : (1 : NovikovSeries D K) β = if β = 0 then 1 else 0 := by
  by_cases h : β = 0
  · subst β
    exact (NovikovSeries.coeff_C_zero D 1).trans (if_pos rfl).symm
  · exact (NovikovSeries.coeff_C_ne D h 1).trans (if_neg h).symm

/-- A coefficientwise inverse equation is an actual matrix inverse in the quotient. -/
theorem inverse_of_coeffs (h : ∀ β ∈ D.bounded E, ∀ i j, mulCoeff D P Q β i j =
    if β = 0 ∧ i = j then 1 else 0) :
    P.map (project D E) * Q.map (project D E) = 1 := by
  funext i j
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, RingHom.mapMatrix_apply]
  rw [← (project D E).mapMatrix.map_one, RingHom.mapMatrix_apply]
  apply (quotient_eq_iff D E _ _).mpr
  intro β hb
  change NovikovSeries.coeff D β ((P * Q) i j) = _
  rw [Matrix.mul_apply, map_sum]
  rw [show (∑ k, NovikovSeries.coeff D β (P i k * Q k j)) = _ from h β hb i j]
  by_cases hij : i = j
  · subst j
    simp only [and_true, Matrix.one_apply_eq, coeff_one]
  · simp only [hij, and_false, if_false, Matrix.one_apply_ne hij]
    rfl

/-- The two checked transformations define a linear equivalence, including nilpotent
positive curve coefficients. -/
def Certified.basisEquiv (f : Certified D E g P Q eta u) :
    (ι → Coefficients D K E) ≃ₗ[Coefficients D K E] (ι → Coefficients D K E) :=
  Matrix.toLin'OfInv (inverse_of_coeffs f.inverseForward) (inverse_of_coeffs f.forwardInverse)

/-- The exact surface metric is recovered, with all positive-degree cross terms. -/
theorem Certified.metric_eq (f : Certified D E g P Q eta u) :
    (P.map (project D E)).transpose * diagonal (fun i ↦ project D E (g i)) *
        (P.map (project D E)) = eta.map (project D E) := by
  funext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply,
    ← map_mul, ← map_sum]
  apply (quotient_eq_iff D E _ _).mpr
  intro β hb
  change NovikovSeries.coeff D β (∑ k, P k i * g k * P k j) = _
  rw [map_sum]
  exact f.metric β hb i j

/-- The submitted surface unit is precisely the sum of the moving projectors. -/
theorem Certified.unit_eq (f : Certified D E g P Q eta u) :
    f.basisEquiv (fun i ↦ project D E (u i)) = 1 := by
  funext i
  change (∑ j, project D E (P i j) * project D E (u j)) = 1
  rw [← map_one (project D E)]
  simp only [← map_mul, ← map_sum]
  apply (quotient_eq_iff D E _ _).mpr
  intro β hb
  change NovikovSeries.coeff D β (∑ j, P i j * u j) = _
  rw [map_sum, coeff_one]
  exact f.unit β hb i

/-- Surface quantum multiplication pulled back from the moving idempotents. -/
def Certified.product (f : Certified D E g P Q eta u) (a b : ι → Coefficients D K E) :=
  f.basisEquiv.symm (f.basisEquiv a * f.basisEquiv b)

/-- Restriction diagonalizes the transported product at every retained effective class. -/
theorem Certified.product_eq (f : Certified D E g P Q eta u) (a b : ι → Coefficients D K E) :
    f.basisEquiv (f.product a b) = f.basisEquiv a * f.basisEquiv b :=
  f.basisEquiv.apply_symm_apply _

/-- Applying the submitted full restriction matrix represents precisely the checked equivalence. -/
theorem Certified.restrict_project (f : Certified D E g P Q eta u) (a : ι → NovikovSeries D K) :
    (fun i ↦ project D E ((P *ᵥ a) i)) = f.basisEquiv (fun i ↦ project D E (a i)) := by
  funext i
  change project D E (∑ j, P i j * a j) = ∑ j, project D E (P i j) * project D E (a j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ map_mul _ _ _)

variable [Algebra ℚ K] {S : Type} [Fintype S] {C : StableCurveCohomology K}
    {N : ℕ} {h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K}

/-- Evaluate a checked moving-frame action on surface insertions and take the full curve
coefficient after summing over all contributions from the moving basis at each leg. -/
def Certified.surfaceClass (_f : Certified D E g P Q eta u)
    (c : GiventalNovikovJet.Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S) (a : S → ι → NovikovSeries D K) :
    C.H genus S :=
  GiventalNovikovGraphAction.graphClass c β hβ genus Z (fun s ↦ P *ᵥ a s)

end AxiomaticGW.GKM.GiventalNovikovFrame

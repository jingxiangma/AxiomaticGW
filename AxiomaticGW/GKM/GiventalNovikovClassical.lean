/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphAction
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # The zero curve coefficient of a semisimple graph class

The zero effective class has a single splitting. Its coefficient therefore preserves
the products used in the moving metric, translations, inverse legs and edge tensors.
At every finite loop order the whole graph class at zero agrees with the localized
field action, including the zero coefficients of the moving surface insertions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovClassical

open GiventalNovikovJet GiventalNovikovEdge
open GiventalGraphAction (Factors translation)
open Matrix

variable {B K : Type*} [AddCancelCommMonoid B]
    {D : EffectiveCurveMonoid B} {E : ℕ}

section Augmentation
variable [CommRing K]

/-- Evaluation at the zero effective class as a ring map on the Novikov series. -/
def augmentation (D : EffectiveCurveMonoid B) : NovikovSeries D K →+* K where
  toFun a := a 0
  map_zero' := rfl
  map_one' := NovikovSeries.coeff_C_zero D 1
  map_add' _ _ := rfl
  map_mul' a b := by
    change NovikovSeries.coeff D 0 (a * b) = _
    rw [NovikovSeries.coeff_mul, D.splittings_zero, Finset.sum_singleton]
    rfl

/-- Every finite energy quotient still has the augmentation to the coefficient ring. -/
def zeroCoeff (D : EffectiveCurveMonoid B) (E : ℕ) : Coefficients D K E →+* K :=
  Ideal.Quotient.lift _ (augmentation D) (fun a ha ↦ ha 0 ((D.mem_bounded _ _).mpr
    (by rw [map_zero]; exact Nat.zero_le _)))

theorem zeroCoeff_project (a : NovikovSeries D K) :
    zeroCoeff D E (project D E a) = a 0 := rfl

theorem zeroCoeff_eq_coeffAt (hb : 0 ∈ D.bounded E) (x : Coefficients D K E) :
    zeroCoeff D E x = GiventalNovikovGraphAction.coeffAt ⟨0, hb⟩ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (GiventalNovikovGraphAction.coeffAt_project ⟨0, hb⟩ a).symm

end Augmentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B] [Field K] [Algebra ℚ K]
    {N : ℕ} {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

omit [DecidableEq B] in
private theorem zeroCoeff_rational (r : ℚ) :
    zeroCoeff D E (algebraMap ℚ (Coefficients D K E) r) = algebraMap ℚ K r :=
  NovikovSeries.coeff_C_zero D _

omit [Algebra ℚ K] in
private theorem metric_zero (c : Certified D E N g h R T) (i : ι) :
    g i 0 = (h i 0)⁻¹ := by
  have hb : 0 ∈ D.bounded E := (D.mem_bounded _ _).mpr (by rw [map_zero]; exact Nat.zero_le _)
  have hp : g i 0 * h i 0 = 1 := by
    simpa only [productCoeff, D.splittings_zero, Finset.sum_singleton, if_true]
      using c.inverseMetric 0 hb i
  exact (inv_eq_of_mul_eq_one_left hp).symm

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] in
private theorem zeroCoeff_translation (i : ι) (κ : ℕ+ →₀ ℕ) :
    zeroCoeff D E (translation (fun n j ↦ project D E (T n j)) i κ) =
      translation (fun n j ↦ T n j 0) i κ := by
  simp only [translation, map_sum, map_mul, map_natCast, map_prod, zeroCoeff_rational,
    zeroCoeff_project]

variable {S : Type} [Fintype S]

/-- Specializing a decorated graph commutes with its full contraction and its
automorphism denominator, for arbitrary Novikov-valued marked insertions. -/
theorem coefficient_zero (c : Certified D E N g h R T)
    (G : DecoratedStableGraph S) (a : S → ι → NovikovSeries D K) :
    zeroCoeff D E ((GiventalNovikovGraphAction.factors c).coefficient G a) =
      (GiventalGraphAction.factors (c.classical D)).coefficient G (fun s i ↦ a s i 0) := by
  simp only [Factors.coefficient, Factors.colored, GiventalNovikovGraphAction.factors,
    GiventalGraphAction.factors, GiventalGraphAction.leg, inverseLeg, GiventalNovikovEdge.edge,
    GiventalMetricEdge.edge, GiventalMetricEdge.numerator, GiventalEdge.edge,
    GiventalEdge.numerator, Matrix.map_apply, map_mul, map_sum, map_prod, map_pow,
    map_neg, map_one, map_sub, apply_ite,
    map_zero, zeroCoeff_rational, zeroCoeff_translation, zeroCoeff_project, metric_zero c]

/-- At the same loop precision the entire zero-curve graph class is the localized-field
action. The result holds for any retained energy bound and any realization of the strata. -/
theorem graphClass_zero (c : Certified D E N g h R T) (hb : 0 ∈ D.bounded E)
    (genus : ℕ) {C : StableCurveCohomology K} (Z : StrataRealization C genus S)
    (a : S → ι → NovikovSeries D K) :
    GiventalNovikovGraphAction.graphClass c 0 hb genus Z a =
      GiventalGraphAction.graphClass (c.classical D) genus Z (fun s i ↦ a s i 0) := by
  classical
  unfold GiventalNovikovGraphAction.graphClass GiventalGraphAction.graphClass Factors.graphClass
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun t : K ↦ t • Z.map (StrataModule.basis x))
  induction x using Quotient.inductionOn with
  | h G =>
    change GiventalNovikovGraphAction.coeffAt ⟨0, hb⟩ (if G.1.codimension ≤ N then _ else 0) =
      (if G.1.codimension ≤ N then _ else 0)
    rw [← zeroCoeff_eq_coeffAt hb]
    by_cases hd : G.1.codimension ≤ N
    · simpa only [if_pos hd] using coefficient_zero c G.1 a
    · simp only [if_neg hd, map_zero]

/-- For states in the original surface basis the zero coefficient uses the classical
forward basis matrix and the zero coefficients of all marked states. -/
theorem surfaceClass_zero {P Q η : Matrix ι ι (NovikovSeries D K)} {u : ι → NovikovSeries D K}
    (f : GiventalNovikovFrame.Certified D E g P Q η u)
    (c : Certified D E N g h R T) (hb : 0 ∈ D.bounded E)
    (genus : ℕ) {C : StableCurveCohomology K} (Z : StrataRealization C genus S)
    (a : S → ι → NovikovSeries D K) :
    f.surfaceClass c 0 hb genus Z a = GiventalGraphAction.graphClass (c.classical D) genus Z
      (fun s ↦ P.map (augmentation D) *ᵥ fun j ↦ a s j 0) := by
  unfold GiventalNovikovFrame.Certified.surfaceClass
  rw [graphClass_zero]
  apply congrArg (GiventalGraphAction.graphClass _ genus Z)
  funext s i
  exact RingHom.map_mulVec (augmentation D) P (a s) i

end AxiomaticGW.GKM.GiventalNovikovClassical

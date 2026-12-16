/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.ForgetfulNonseparatingKappa
public import AxiomaticGW.CohFT.ForgetfulSeparatingKappa
public import AxiomaticGW.CohFT.PsiGluing
public import AxiomaticGW.Tautological.ForgottenCotangentProducts

/-! # Boundary restrictions of the iterated translations on a smooth vertex

A list of forgotten powers is one term in the Givental translation. Restrict all its
kappa factors and the old marked cotangents across either clutching map. The equalities
are valid against every boundary insertion before integration, by projection and proper
composition. Across a separating node each kappa factor can lie on either component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslatedCorolla
open ForgottenCotangentProducts PsiBoundaryExpansion
open scoped TensorProduct

private theorem polynomial_push {A B : Type*} [CommRing A] [CommRing B] (f : B →+ A)
    (x : ℕ → A) (y : ℕ → B) (h : ∀ i z, x i * f z = f (y i * z))
    (ts : List (List ℕ)) (z : B) : polynomial x ts * f z = f (polynomial y ts * z) := by
  have hv (t : List ℕ) (b : B) : value x t * f b = f (value y t * b) := by
    induction t with
    | nil => simp only [value, List.map_nil, List.prod_nil, one_mul]
    | cons m t ih =>
      change (x m * value x t) * f b = f ((y m * value y t) * b)
      rw [mul_assoc, ih, h, mul_assoc]
  induction ts with
  | nil => simp only [polynomial, List.map_nil, List.sum_nil, zero_mul, map_zero]
  | cons t ts ih =>
    change (value x t + polynomial x ts) * f z = f ((value y t + polynomial y ts) * z)
    rw [add_mul, add_mul, map_add, hv, ih]

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (B : GluingForgetfulCompatibility F N)

include F N Kψ Q hK H B

/-- With both cut flags on the same component, the entire iterated translation and
every old cotangent factor move to the normalization. -/
theorem handle (J : ForgetfulNonseparatingComposition U N) (g : ℕ) (S : Type) [Fintype S]
    (st : StableArity (g + 1) S) (d : S → ℕ) (t : List ℕ) (z : C.H g (Option (Option S))) :
    push U P (g + 1) S st d t * N.push g S st z =
      N.push g S st (push U P g (Option (Option S)) (StableArity.double_option_iff.mpr st)
        (PsiClasses.nonseparatingPowers d) t * z) := by
  rw [push_eq U F N P Kψ Q hK H, push_eq U F N P Kψ Q hK H, mul_assoc]
  erw [polynomial_push (N.push g S st).toAddMonoidHom _ _ (J.kappa_mul_push P F B g S st)
    (terms t) z]
  erw [← N.projection_formula]
  rw [P.nonseparating_monomial, mul_assoc]

/-- The two places at which a kappa index can land under separating pullback. -/
def splitKappa (g g' : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (s' : StableArity g' (Option T)) (m : ℕ) :
    C.H g (Option S) ⊗[K] C.H g' (Option T) :=
  P.kappa U g _ s m ⊗ₜ[K] (1 : C.H g' (Option T)) +
    (1 : C.H g (Option S)) ⊗ₜ[K] P.kappa U g' _ s' m

omit Kψ Q hK H in
private theorem split_push (J : ForgetfulSeparatingComposition U F)
    (g g' : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (s' : StableArity g' (Option T)) (m : ℕ)
    (z : C.H g (Option S) ⊗[K] C.H g' (Option T)) :
    P.kappa U (g + g') (S ⊕ T) (s.separating s') m * F.push g g' S T s s' z =
      F.push g g' S T s s' (splitKappa U P g g' S T s s' m * z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul x y =>
    rw [J.kappa_mul_push P N B, splitKappa, add_mul, map_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add z w hz hw => rw [map_add, mul_add, hz, hw, mul_add, map_add]

/-- For a separating node the old labelled cotangents stay on their components.
Each kappa in the translated vertex distributes across the two factors with
the multiplicities of the iterated forgetful pushforward. -/
theorem separating (J : ForgetfulSeparatingComposition U F)
    (g g' : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (s' : StableArity g' (Option T)) (d : S ⊕ T → ℕ)
    (t : List ℕ) (z : C.H g (Option S) ⊗[K] C.H g' (Option T)) :
    push U P (g + g') (S ⊕ T) (s.separating s') d t * F.push g g' S T s s' z =
      F.push g g' S T s s'
        ((P.monomial g (Option S) s (PsiClasses.separatingLeftPowers d) ⊗ₜ[K]
          P.monomial g' (Option T) s' (PsiClasses.separatingRightPowers d)) *
          polynomial (splitKappa U P g g' S T s s') (terms t) * z) := by
  rw [push_eq U F N P Kψ Q hK H, mul_assoc]
  erw [polynomial_push (F.push g g' S T s s').toAddMonoidHom _ _
    (split_push U F N P B J g g' S T s s') (terms t) z]
  erw [← F.projection_formula]
  rw [P.separating_monomial, mul_assoc]

/-- Numerical boundary pullback of an arbitrary translated vertex, tested against
any class on the normalization. -/
theorem handle_pair (J : ForgetfulNonseparatingComposition U N) (g : ℕ) (S : Type) [Fintype S]
    (st : StableArity (g + 1) S) (d : S → ℕ) (t : List ℕ) (z : C.H g (Option (Option S))) :
    let h := StableArity.double_option_iff.mpr st
    I.integrate g _ h (C.nonseparating g S st (push U P (g + 1) S st d t) * z) =
      I.integrate g _ h (push U P g _ h (PsiClasses.nonseparatingPowers d) t * z) := by
  dsimp only
  rw [← N.integrate_mul_push, handle U F N P Kψ Q hK H B J, N.integrate_push]

/-- Separating restriction of the translated vertex against an arbitrary tensor
of boundary insertions, retaining the multiplicities in the kappa polynomial. -/
theorem separating_pair (J : ForgetfulSeparatingComposition U F)
    (g g' : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (s' : StableArity g' (Option T)) (d : S ⊕ T → ℕ)
    (t : List ℕ) (z : C.H g (Option S) ⊗[K] C.H g' (Option T)) :
    I.tensorIntegral g g' _ _ s s' (C.separating g g' S T s s'
      (push U P (g + g') (S ⊕ T) (s.separating s') d t) * z) =
    I.tensorIntegral g g' _ _ s s'
      ((P.monomial g (Option S) s (PsiClasses.separatingLeftPowers d) ⊗ₜ[K]
        P.monomial g' (Option T) s' (PsiClasses.separatingRightPowers d)) *
        polynomial (splitKappa U P g g' S T s s') (terms t) * z) := by
  rw [← F.integrate_mul_push, separating U F N P Kψ Q hK H B J, F.integrate_push]

end AxiomaticGW.GKM.GiventalTranslatedCorolla

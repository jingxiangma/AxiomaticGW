/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.ForgetfulKappa
public import AxiomaticGW.Tautological.ForgetfulIntegrals

/-! # Simultaneous pushforward of positive powers at forgotten markings

Pulling back every old kappa gives one new cotangent correction for each
factor. Their subsets account for the indices that merge at the next push.
The remaining cotangent markings are retained with their full powers.
-/

@[expose] public section
namespace AxiomaticGW.ForgottenCotangentProducts
open PsiBoundaryExpansion

/-- Add one newly forgotten power to an existing product of kappas. Each old
index can stay separate or join the index at the new marking. -/
def merge : List ℕ → ℕ → List (List ℕ)
  | [], b => [[b]]
  | a :: t, b => ((merge t b).map (a :: ·)) ++ merge t (a+b)

/-- Successive pushes in their geometric order. Repeated terms retain their multiplicities. -/
def terms : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: t => (terms t).flatMap (merge · a)

/-- Evaluate a list of kappa indices as the product of their assigned classes. -/
def value {A : Type*} [CommSemiring A] (k : ℕ → A) (t : List ℕ) : A :=
  (t.map k).prod

/-- Sum the evaluated kappa products, retaining repeated terms with multiplicity. -/
def polynomial {A : Type*} [CommSemiring A] (k : ℕ → A) (ts : List (List ℕ)) : A :=
  (ts.map (value k)).sum

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C)

/-- Actual iterated forgetful pushforward, retaining arbitrary powers at the old markings.
An index a in the list denotes a new marking with cotangent power a+1. -/
def push (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : S → ℕ) : List ℕ → C.H g S
  | [] => P.monomial g S h d
  | b :: t => U.push g S h (push g (Option S) h.option (fun s ↦ s.elim (b+1) d) t)

private theorem polynomial_merge {A : Type*} [CommSemiring A] (k : ℕ → A) (t : List ℕ) (a b : ℕ) :
    polynomial k (merge (a::t) b) =
      k a * polynomial k (merge t b) + polynomial k (merge t (a+b)) := by
  simp only [merge, polynomial, List.map_append, List.sum_append, List.map_map]
  congr 1
  induction merge t b with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ← ih]
    rfl

include Q hK H in
/-- Push one new cotangent against any product of upstairs kappas. -/
theorem push_product (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (t : List ℕ) (b : ℕ) :
    U.push g S h (value (P.kappa U g (Option S) h.option) t *
      P.psi g (Option S) h.option none ^ (b+1)) = polynomial (P.kappa U g S h) (merge t b) := by
  induction t generalizing b with
  | nil => simp only [value, List.map_nil, List.prod_nil, one_mul, merge, polynomial,
      List.map_cons, List.prod_cons, mul_one, List.sum_cons, List.sum_nil, add_zero]; rfl
  | cons a t ih =>
    have hk := sub_eq_iff_eq_add.mp (Q.forget_kappa N P K hK H g S h a).symm
    change U.push g S h ((P.kappa U g _ h.option a * value (P.kappa U g _ h.option) t) *
      P.psi g _ h.option none ^ (b+1)) = _
    rw [hk, add_mul, add_mul, map_add, mul_assoc, U.projection_formula, ih,
      mul_right_comm (P.psi g _ h.option none ^ a), ← pow_add,
      show a+(b+1) = (a+b)+1 by omega, mul_comm _ (value _ _), ih, polynomial_merge]

include hK H in
private theorem retained (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : S → ℕ)
    (b : ℕ) (z : C.H g (Option S)) :
    U.push g S h (P.monomial g _ h.option (fun s ↦ s.elim (b+1) d) * z) =
      P.monomial g S h d * U.push g S h (z * P.psi g _ h.option none ^ (b+1)) := by
  classical
  let x := P.psi g (Option S) h.option none
  have split : P.monomial g _ h.option (fun s ↦ s.elim (b+1) d) * z =
      P.monomial g _ h.option (fun s ↦ s.elim 0 d) * (z * x^(b+1)) := by
    simp only [PsiClasses.monomial, Fintype.prod_option, Option.elim_none, Option.elim_some,
      pow_zero, one_mul, x]
    ring
  have hz (s : S) :
      (if d s = 0 then 0 else tailPush F h s (P.monomial g S h (Function.update d s (d s-1)))) *
        (z * x^(b+1)) = 0 := by
    split_ifs
    · rw [zero_mul]
    · rw [show tailPush F h s _ * (z * x^(b+1)) =
          (x * tailPush F h s (P.monomial g S h (Function.update d s (d s-1)))) * (z*x^b)
            by ring, newPsi_mul_tailPush, zero_mul]
  rw [split, ← U.projection_formula, forget_monomial F N P K hK H, sub_mul, Finset.sum_mul]
  dsimp only [x] at hz ⊢
  simp only [hz, Finset.sum_const_zero, sub_zero]

include Q hK H in
private theorem push_polynomial (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
    (ts : List (List ℕ)) (b : ℕ) :
    U.push g S h (polynomial (P.kappa U g _ h.option) ts *
      P.psi g _ h.option none ^ (b+1)) = polynomial (P.kappa U g S h) (ts.flatMap (merge · b)) := by
  induction ts with
  | nil => simp only [polynomial, List.map_nil, List.sum_nil, zero_mul, map_zero, List.flatMap_nil]
  | cons a ts ih =>
    simp only [polynomial, List.map_cons, List.sum_cons, add_mul, map_add, List.flatMap_cons,
      List.map_append, List.sum_append]
    exact congrArg₂ (· + ·) (push_product U F N P K Q hK H g S h a b) ih

include Q hK H in
/-- All simultaneous unit translations are computed by the actual geometric forgetful maps. -/
theorem push_eq (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : S → ℕ) (t : List ℕ) :
    push U P g S h d t = P.monomial g S h d * polynomial (P.kappa U g S h) (terms t) := by
  induction t generalizing S with
  | nil => simp only [push, terms, polynomial, value, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_nil, add_zero, mul_one]
  | cons b t ih =>
    rw [push, ih, retained U F N P K hK H,
      push_polynomial U F N P K Q hK H, terms]

end AxiomaticGW.ForgottenCotangentProducts

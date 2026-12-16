/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTranslatedCorolla

/-! # Distributing the forgotten translation markings across a separating node

Each forgotten marking is assigned to exactly one component. The two lists
on the components retain the order of the original pushforwards. The proof
accounts for all ways in which successive forgetful pushforwards merge
cotangent powers into repeated kappa factors.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalTranslationSplitting
open ForgottenCotangentProducts

variable {A : Type*} [AddCommMonoid A]

/-- All assignments of an ordered list to the two labelled components. -/
def placements {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: t =>
    ((placements t).map (fun p ↦ (a :: p.1, p.2))) ++
      ((placements t).map (fun p ↦ (p.1, a :: p.2)))

/-- Equal exponents at distinct marks still give separate choices. -/
theorem length_placements {α : Type*} (t : List α) : (placements t).length = 2 ^ t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => simp only [placements, List.length_append, List.length_map, ih,
      List.length_cons, pow_succ, Nat.mul_two]

private def total {α : Type*} (l : List α) (f : α → A) : A := (l.map f).sum

private theorem total_add {α : Type*} (l : List α) (f h : α → A) :
    total l (fun i ↦ f i + h i) = total l f + total l h := by
  simp only [total, List.sum_map_add]

private theorem total_flat {α β : Type*} (l : List α) (f : α → List β) (h : β → A) :
    total (l.flatMap f) h = total l (fun a ↦ total (f a) h) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simpa only [List.flatMap_cons, total, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using congrArg (total (f a) h + ·) ih

private theorem total_comm {α β : Type*} (l : List α) (r : List β) (f : α → β → A) :
    total l (fun i ↦ total r (f i)) = total r (fun j ↦ total l (fun i ↦ f i j)) := by
  induction l with
  | nil =>
    change 0 = (r.map (fun _ ↦ (0 : A))).sum
    simp only [List.sum_map_zero]
  | cons a t ih =>
    change total r (f a) + total t (fun i ↦ total r (f i)) =
      total r (fun j ↦ f a j + total t (fun i ↦ f i j))
    rw [total_add, ih]

private theorem total_merge (l : List ℕ) (a b : ℕ) (f : List ℕ → A) :
    total (merge (a :: l) b) f =
      total (merge l b) (fun t ↦ f (a :: t)) + total (merge l (a + b)) f := by
  simp only [merge, total, List.map_append, List.sum_append, List.map_map, Function.comp_def]

private theorem total_placements {α : Type*} (l : List α) (a : α) (f : List α × List α → A) :
    total (placements (a :: l)) f =
      total (placements l) (fun p ↦ f (a :: p.1, p.2) + f (p.1, a :: p.2)) := by
  rw [total_add]
  simp only [placements, total, List.map_append, List.sum_append, List.map_map, Function.comp_def]

/-- Choose the component of a newly forgotten mark. Only the kappa blocks
on that component can merge with its index. -/
private theorem merge_placements (l : List ℕ) (b : ℕ) (f : List ℕ × List ℕ → A) :
    total (merge l b) (fun t ↦ total (placements t) f) =
      total (placements l) (fun p ↦
        total (merge p.1 b) (fun L ↦ f (L, p.2)) +
        total (merge p.2 b) (fun R ↦ f (p.1, R))) := by
  induction l generalizing b f with
  | nil => simp only [merge, placements, total, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.cons_append, List.nil_append]
  | cons a t ih =>
    rw [total_merge, total_placements]
    simp_rw [total_placements, total_add]
    rw [ih, ih, ih]
    simp_rw [← total_add, total_merge]
    apply congrArg (total (placements t))
    funext p
    abel

private theorem terms_placements (l : List ℕ) (f : List ℕ × List ℕ → A) :
    total (terms l) (fun t ↦ total (placements t) f) =
      total (placements l) (fun p ↦ total (terms p.1) (fun x ↦
        total (terms p.2) (fun y ↦ f (x,y)))) := by
  induction l generalizing f with
  | nil => simp only [terms, placements, total, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  | cons a t ih =>
    rw [terms, total_flat]
    simp_rw [merge_placements]
    rw [ih, total_placements]
    apply congrArg (total (placements t))
    funext p
    simp only [terms, total_flat, total_add]
    congr 1
    apply congrArg (total (terms p.1))
    funext x
    exact total_comm _ _ (fun y v ↦ f (v, y))

variable {R R' : Type*} [CommSemiring R] [CommSemiring R']

private theorem total_left {α : Type*} (l : List α) (c : R) (f : α → R) :
    total l (fun a ↦ c * f a) = c * total l f := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons a t ih =>
    change c * f a + total t _ = c * (f a + total t f)
    rw [ih, mul_add]

private theorem value_cons (k : ℕ → R) (a : ℕ) (l : List ℕ) :
    value k (a :: l) = k a * value k l := rfl

private theorem value_split (k h : ℕ → R) (l : List ℕ) :
    value (fun a ↦ k a + h a) l =
      total (placements l) (fun p ↦ value k p.1 * value h p.2) := by
  induction l with
  | nil => simp only [placements, total, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, value, List.prod_nil, mul_one, add_zero]
  | cons a t ih =>
    rw [total_placements, value_cons, ih, ← total_left]
    apply congrArg (total (placements t))
    funext p
    simp only [value_cons]
    ring

/-- The forgetful polynomial on a sum of component kappa classes factors as the
sum of products of the two forgetful polynomials over all marked placements. -/
theorem polynomial_split (k h : ℕ → R) (l : List ℕ) :
    polynomial (fun i ↦ k i + h i) (terms l) =
      ((placements l).map (fun p ↦ polynomial k (terms p.1) * polynomial h (terms p.2))).sum := by
  change total (terms l) (fun t ↦ value (fun i ↦ k i + h i) t) = total (placements l) _
  simp_rw [value_split]
  rw [terms_placements]
  apply congrArg (total (placements l))
  funext p
  simp_rw [total_left]
  conv_lhs => arg 2; ext; rw [mul_comm]
  rw [total_left, mul_comm]
  rfl

private theorem polynomial_map (f : R →+* R') (k : ℕ → R) (ts : List (List ℕ)) :
    polynomial (fun i ↦ f (k i)) ts = f (polynomial k ts) := by
  simp only [polynomial, map_list_sum, List.map_map, Function.comp_def, value,
    map_list_prod]
  rfl

open scoped TensorProduct
open GiventalTranslatedCorolla PsiBoundaryExpansion
universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (B : GluingForgetfulCompatibility F N)
    (J : ForgetfulSeparatingComposition U F)

variable {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (t : StableArity h (Option T))

private theorem tensor_split (l : List ℕ) :
    polynomial (splitKappa U P g h S T s t) (terms l) =
      ((placements l).map (fun p ↦
        polynomial (P.kappa U g _ s) (terms p.1) ⊗ₜ[K]
          polynomial (P.kappa U h _ t) (terms p.2))).sum := by
  let left : C.H g (Option S) →+* C.H g (Option S) ⊗[K] C.H h (Option T) :=
    Algebra.TensorProduct.includeLeftRingHom
  let right : C.H h (Option T) →+* C.H g (Option S) ⊗[K] C.H h (Option T) :=
    Algebra.TensorProduct.includeRight.toRingHom
  change polynomial (fun i ↦ left (P.kappa U g _ s i) + right (P.kappa U h _ t i)) _ = _
  rw [polynomial_split]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [polynomial_map, polynomial_map]
  change (_ ⊗ₜ[K] 1) * (1 ⊗ₜ[K] _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include F N Kψ Q hK H B J

/-- Restriction of an actual iterated pushforward to a separating node. On each
side the factors are again iterated pushforwards, with the old cotangents expressed
in the two component label sets. The identity holds against any boundary class. -/
theorem separating_placements (d : S ⊕ T → ℕ) (l : List ℕ)
    (z : C.H g (Option S) ⊗[K] C.H h (Option T)) :
    push U P (g + h) (S ⊕ T) (s.separating t) d l * F.push g h S T s t z =
      F.push g h S T s t
        (((placements l).map (fun p ↦
          push U P g _ s (PsiClasses.separatingLeftPowers d) p.1 ⊗ₜ[K]
            push U P h _ t (PsiClasses.separatingRightPowers d) p.2)).sum * z) := by
  rw [GiventalTranslatedCorolla.separating U F N P Kψ Q hK H B J, tensor_split]
  apply congrArg (F.push g h S T s t)
  apply congrArg (· * z)
  change _ * total (placements l) _ = total (placements l) _
  rw [← total_left]
  apply congrArg (total (placements l))
  funext p
  rw [push_eq U F N P Kψ Q hK H, push_eq U F N P Kψ Q hK H,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The same assignment formula for the actual pullback paired with an arbitrary tensor
on the normalization. -/
theorem separating_pair (d : S ⊕ T → ℕ) (l : List ℕ)
    (z : C.H g (Option S) ⊗[K] C.H h (Option T)) :
    I.tensorIntegral g h _ _ s t
      (C.separating g h S T s t (push U P (g + h) (S ⊕ T) (s.separating t) d l) * z) =
    I.tensorIntegral g h _ _ s t
      (((placements l).map (fun p ↦
        push U P g _ s (PsiClasses.separatingLeftPowers d) p.1 ⊗ₜ[K]
          push U P h _ t (PsiClasses.separatingRightPowers d) p.2)).sum * z) := by
  rw [← F.integrate_mul_push, separating_placements U F N P Kψ Q hK H B J, F.integrate_push]

end AxiomaticGW.GKM.GiventalTranslationSplitting

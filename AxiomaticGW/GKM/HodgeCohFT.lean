/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.DiagonalCohFT
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The normalized Hodge twist of the fixed-point CohFT

Write the total Chern polynomial of the Hodge bundle as
`c(t) = 1 + λ₁t + ⋯ + λ_g t^g`. A tangent character `w` contributes
`c(-1/w)`. Its omitted leading power of `w` is already included in the
Euler weights of the diagonal theory. Whitney restriction and invariance
under adding a trivial line give the two sewings before integration.
-/

@[expose] public section

namespace AxiomaticGW.GKM.HodgeCohFT

open TensorProduct DiagonalCohFT
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Geometric input at the level of Chern classes. The separating formula is
the Whitney formula for the direct sum of the component Hodge bundles.
The nonseparating restriction adds a trivial line with total Chern class one. -/
structure HodgeChernPolynomial (C : StableCurveCohomology K) where
  /-- Total Chern polynomial, indexed by stable marked curves. -/
  total : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S → Polynomial (C.H g S)
  /-- Rank of the Hodge bundle bounds the Chern indices. -/
  rank : ∀ g (S : Type) [Fintype S] h, (total g S h).natDegree ≤ g
  /-- Zeroth Chern class is one. -/
  constant : ∀ g (S : Type) [Fintype S] h, (total g S h).coeff 0 = 1
  /-- The coefficient of degree d is a cohomology class in codimension d. -/
  homogeneous : ∀ g (S : Type) [Fintype S] h d, (total g S h).coeff d ∈ (C.H g S).degree d
  /-- Relabelling carries every Chern class to the corresponding class. -/
  rename : ∀ g (S T : Type) [Fintype S] [Fintype T] hS hT (e : S ≃ T),
    (total g S hS).map (C.rename g S T hS hT e).toAlgHom.toRingHom = total g T hT
  /-- The Hodge bundle pulls back on forgetting a mark. -/
  forget : ∀ g (S : Type) [Fintype S] h,
    (total g S h).map (C.forget g S h).toRingHom = total g (Option S) (StableArity.option h)
  /-- Normalizing a loop preserves the total Chern polynomial. -/
  nonseparating : ∀ g (S : Type) [Fintype S] h,
    (total (g + 1) S h).map (C.nonseparating g S h).toRingHom =
      total g (Option (Option S)) (StableArity.double_option_iff.mpr h)
  /-- On a separating boundary the two pulled-back Chern polynomials multiply. -/
  separating : ∀ g₁ g₂ (S T : Type) [Fintype S] [Fintype T] h₁ h₂,
    (total (g₁ + g₂) (S ⊕ T) (StableArity.separating h₁ h₂)).map
      (C.separating g₁ g₂ S T h₁ h₂).toRingHom =
        (total g₁ (Option S) h₁).map (Algebra.TensorProduct.includeLeft (R := K) (S := K)
          (A := (C.H g₁ (Option S)).carrier) (B := (C.H g₂ (Option T)).carrier)).toRingHom *
        (total g₂ (Option T) h₂).map (Algebra.TensorProduct.includeRight (R := K)
          (A := (C.H g₁ (Option S)).carrier) (B := (C.H g₂ (Option T)).carrier)).toRingHom

/-- Trivial bundles of rank g have total Chern polynomial one at every
arity. This gives the untwisted algebraic example of the geometric inputs. -/
noncomputable def untwistedChernData (C : StableCurveCohomology K) : HodgeChernPolynomial C where
  total := fun _ _ _ _ ↦ 1
  rank := by intros; simp only [Polynomial.natDegree_one, Nat.zero_le]
  constant := by intros; exact Polynomial.coeff_one_zero
  homogeneous := by
    intro g S _ h d
    by_cases hd : d = 0
    · subst d
      rw [Polynomial.coeff_one_zero]
      exact SetLike.GradedOne.one_mem
    · rw [Polynomial.coeff_one, if_neg hd]
      exact ((C.H g S).degree d).zero_mem
  rename := by intros; exact Polynomial.map_one _
  forget := by intros; exact Polynomial.map_one _
  nonseparating := by intros; exact Polynomial.map_one _
  separating := by intros; simp only [Polynomial.map_one, mul_one]

variable {C : StableCurveCohomology K} (H : HodgeChernPolynomial C)

omit [Algebra ℚ K] in
private theorem map_eval_parameter {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (P : Polynomial A) (t : K) :
    f (P.eval (algebraMap K A t)) = (P.map f.toRingHom).eval (algebraMap K B t) := by
  rw [← f.commutes t]
  exact (Polynomial.eval_map_apply f.toRingHom (algebraMap K A t)).symm

/-- Evaluation of the total Chern polynomial at a scalar is multiplicative on
stable curves. Using a negative reciprocal tangent character gives the
normalized Euler factor of the dual Hodge bundle in localization. -/
noncomputable def evaluate (t : K) : MultiplicativeClass C where
  value g S _ h := (H.total g S h).eval (algebraMap K (C.H g S) t)
  rename := by
    intro g S T _ _ hS hT e
    rw [← H.rename g S T hS hT e]
    exact map_eval_parameter (C.rename g S T hS hT e).toAlgHom _ t
  forget := by
    intro g S _ h
    rw [← H.forget g S h]
    exact map_eval_parameter (C.forget g S h) _ t
  nonseparating := by
    intro g S _ h
    rw [← H.nonseparating g S h]
    exact map_eval_parameter (C.nonseparating g S h) _ t
  separating := by
    intro g₁ g₂ S T _ _ h₁ h₂
    rw [map_eval_parameter, H.separating, Polynomial.eval_mul, ← map_eval_parameter,
      ← map_eval_parameter, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  three := by
    rw [Polynomial.eq_C_of_natDegree_le_zero (H.rank 0 _ _), H.constant, Polynomial.eval_C]

/-- The finite rank-two Hodge factor supplied by a surface tangent character.
Its coefficients are the actual first and second Chern classes before integration. -/
theorem evaluate_genus_two (S : Type) [Fintype S] (h : StableArity 2 S) (t : K) :
    (evaluate H t).value 2 S h = 1 +
      t • (H.total 2 S h).coeff 1 + t ^ 2 • (H.total 2 S h).coeff 2 := by
  change (H.total 2 S h).eval _ = _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (H.rank 2 S h))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    H.constant, pow_one, Algebra.smul_def, map_pow]
  ring

omit [Algebra ℚ K] in
private theorem prod_tmul {A B J : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (s : Finset J) (a : J → A) (b : J → B) :
    (∏ j ∈ s, (a j ⊗ₜ[K] b j)) = (∏ j ∈ s, a j) ⊗ₜ[K] (∏ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- Combine the normalized factors of all tangent characters at a fixed point. -/
noncomputable def tangentTwist {J : Type*} [Fintype J] (w : J → Kˣ) : MultiplicativeClass C where
  value g S _ h := ∏ j, (evaluate H (-↑((w j)⁻¹))).value g S h
  rename := by intros; simp only [map_prod, (evaluate H _).rename]
  forget := by intros; simp only [map_prod, (evaluate H _).forget]
  nonseparating := by intros; simp only [map_prod, (evaluate H _).nonseparating]
  separating := by
    intros
    simp only [map_prod, (evaluate H _).separating, prod_tmul]
  three := by simp only [(evaluate H _).three, Finset.prod_const_one]

/-- The full class-valued degree-zero localization CohFT in the fixed-point
basis, with the tangent Euler factor derived from all the supplied characters. -/
noncomputable def theory {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (tangent : ι → J → Kˣ) : CohFT K (ι → K) C :=
  DiagonalCohFT.theory (fun p ↦ ∏ j, tangent p j) (fun p ↦ tangentTwist H (tangent p))

/-- The trivial Chern data specialize on every tangent frame to the existing
scalar fixed-point TFT, embedded as a class on stable curves. -/
theorem untwisted_omega {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (tangent : ι → J → Kˣ) (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
    (a : S → ι → K) :
    (theory (untwistedChernData C) tangent).omega g S h a = algebraMap K (C.H g S)
      ((FixedPointAlgebra.algebra (fun p ↦ ∏ j, tangent p j)).correlator g S a) := by
  rw [← DiagonalCohFT.untwisted_omega _ g S h a, theory, DiagonalCohFT.theory_omega,
    DiagonalCohFT.theory_omega]
  simp only [tangentTwist, evaluate, untwistedChernData, Polynomial.eval_one,
    Finset.prod_const_one, DiagonalCohFT.untwisted]

/-- In genus two the trace and the two handle factors leave a single Euler
factor. This is the power used by the unintegrated stable vertex. -/
theorem theory_genus_two {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (tangent : ι → J → Kˣ) (S : Type) [Fintype S] (h : StableArity 2 S) (a : S → ι → K) :
    (theory H tangent).omega 2 S h a =
      ∑ p, ((∏ s, a s p) * ↑(∏ j, tangent p j)) •
        (∏ j, (evaluate H (-↑((tangent p j)⁻¹))).value 2 S h) := by
  rw [theory, DiagonalCohFT.theory_omega]
  apply Finset.sum_congr rfl
  intro p _
  rw [pow_two, mul_assoc, Units.inv_mul_cancel_left]
  rfl

end AxiomaticGW.GKM.HodgeCohFT

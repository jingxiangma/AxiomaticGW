/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.CorollaForgetfulRealization
public import AxiomaticGW.Tautological.CorollaForgetfulBinomial

/-! # Forgetting a marking carrying an arbitrary positive kappa product

Expand each upstairs kappa as a pullback plus a power of the forgotten cotangent.
The projection formula then gives the retained product times the merged kappa
generator. Repeated factors have their binomial multiplicities.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.CorollaForgetful

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (P : PsiClasses C) {S : Type} [Fintype S] {g : ℕ}

private theorem powers (A : Type*) [CommMonoid A] (z : A) (v : ℕ+ →₀ ℕ) :
    v.prod (fun i n ↦ (z ^ i.val) ^ n) = z ^ (Finsupp.weight (fun i : ℕ+ ↦ i.val) v) := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum,
    ← pow_mul, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- After choosing the kappa copies retained downstairs, their pullbacks pass
through the proper pushforward and all other powers merge at the forgotten marking. -/
theorem push_retained (s : StableArity g S) (α β : ℕ+ →₀ ℕ) (b : ℕ+) :
    let z := P.psi g (Option S) s.option none
    U.push g S s ((β.prod (fun j n ↦ (C.forget g S s (P.kappa U g S s j.val)) ^ n) *
      (α - β).prod (fun j n ↦ (z ^ j.val) ^ n)) * z ^ (b.val + 1)) =
        β.prod (fun j n ↦ P.kappa U g S s j.val ^ n) * P.kappa U g S s (mergedIndex b α β).val := by
  dsimp only
  let z := P.psi g (Option S) s.option none
  have h : β.prod (fun j n ↦ (C.forget g S s (P.kappa U g S s j.val)) ^ n) =
      C.forget g S s (β.prod (fun j n ↦ P.kappa U g S s j.val ^ n)) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [h, mul_assoc, U.projection_formula, powers, ← pow_add]
  apply congrArg (_ * ·)
  change U.push g S s (z ^ (_ + (b.val + 1))) = U.push g S s (z ^ ((b.val + _) + 1))
  congr 2
  omega

/-- The proper pushforward identity on the complete positive kappa multi-index.
The natural multiplicities count retained copies of equal-indexed kappa factors. -/
theorem push_kappa_product {F : SeparatingPushforward C I} (N : NonseparatingPushforward C I)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : PsiBoundaryExpansion.TailCompatible Kψ F N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C)
    (s : StableArity g S) (α : ℕ+ →₀ ℕ) (b : ℕ+) :
    U.push g S s (α.prod (fun j n ↦ P.kappa U g (Option S) s.option j.val ^ n) *
      P.psi g (Option S) s.option none ^ (b.val + 1)) =
        ∑ β ∈ Finset.Iic α, multiplicity α β •
          (β.prod (fun j n ↦ P.kappa U g S s j.val ^ n) *
            P.kappa U g S s (mergedIndex b α β).val) := by
  classical
  let z := P.psi g (Option S) s.option none
  let x (j : ℕ+) := C.forget g S s (P.kappa U g S s j.val)
  have hk (j : ℕ+) : P.kappa U g (Option S) s.option j.val = x j + z ^ j.val :=
    (sub_eq_iff_eq_add).mp (Q.forget_kappa N P Kψ hK H g S s j.val).symm
  simp_rw [hk]
  rw [binomial α x (fun j ↦ z ^ j.val), Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_assoc (multiplicity α β : C.H g (Option S)),
    mul_assoc (multiplicity α β : C.H g (Option S)),
    ← nsmul_eq_mul, map_nsmul]
  exact congrArg (_ • ·) (push_retained U P s α β b)

end AxiomaticGW.CorollaForgetful

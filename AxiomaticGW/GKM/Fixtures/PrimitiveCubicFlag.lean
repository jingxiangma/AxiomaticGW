/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.Tautological

/-! # The last term of a localization flag on a stable curve
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicFlag

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    (P : PsiClasses C) {g : ℕ} {A : Type} [Fintype A] (h : StableArity g A)

/-- The highest flag power times an arbitrary, possibly inhomogeneous vertex
is still homogeneous of top degree. This uses only the curve grading. -/
theorem top (i : A) (n : ℕ) (hn : StableArity.dimension g A = n) (x : C.H g A) :
    P.psi g A h i ^ n * x ∈ (C.H g A).degree n := by
  have hp : P.psi g A h i ^ n ∈ (C.H g A).degree n := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded n (P.psi_degree g A h i)
  induction x using DirectSum.Decomposition.inductionOn (C.H g A).degree with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | @homogeneous k x =>
    have hm := SetLike.mul_mem_graded hp x.property
    by_cases hk : k = 0
    · subst k
      exact hm
    rw [C.eq_zero_of_dimension_lt g A h (n + k) _ hm (by omega)]
    exact Submodule.zero_mem _
  | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy

end AxiomaticGW.GKM.PrimitiveCubicFlag

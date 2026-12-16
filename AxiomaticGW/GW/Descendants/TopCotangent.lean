/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.Tautological

/-! # Integrating a top cotangent monomial

On a connected stable-curve space only the degree-zero part of an insertion
contributes when the cotangent powers already have the full complex dimension.
-/

@[expose] public section
namespace AxiomaticGW.StableCurveIntegration

universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    (I : StableCurveIntegration C) (D : ConnectedDegreeZero C)
    {g : ℕ} {S : Type} [Fintype S] (h : StableArity g S)

/-- Pairing any class with a homogeneous top-degree class uses only its scalar projection. -/
theorem integrate_mul_top (x y : C.H g S) (hy : y ∈ (C.H g S).degree (StableArity.dimension g S)) :
    I.integrate g S h (x * y) = D.scalar g S h x * I.integrate g S h y := by
  induction x using DirectSum.Decomposition.inductionOn (C.H g S).degree with
  | zero => simp only [zero_mul, map_zero]
  | @homogeneous d x =>
    by_cases hd : d = 0
    · subst d
      let e := D.degreeZeroEquiv g S h
      have hs := e.symm.commutes (e x)
      rw [Algebra.algebraMap_self_apply, e.symm_apply_apply] at hs
      have hx : (x : C.H g S) = algebraMap R (C.H g S) (e x) := congrArg Subtype.val hs
      rw [hx, AlgHom.commutes, Algebra.algebraMap_self_apply, ← Algebra.smul_def, map_smul,
        smul_eq_mul]
    · have hp : EvenGradedAlgebra.projZeroAlgHom (C.H g S) x = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne _ x.property hd)
      change _ = (D.degreeZeroEquiv g S h) (EvenGradedAlgebra.projZeroAlgHom (C.H g S) x) * _
      rw [hp, map_zero, zero_mul]
      exact I.integrate_of_degree_ne g S h (d + StableArity.dimension g S) _
        (SetLike.mul_mem_graded x.property hy) (by omega)
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]

/-- A full-dimensional cotangent monomial contributes its own intersection number. -/
theorem integrate_mul_top_monomial (P : PsiClasses C) (x : C.H g S) (k : S → ℕ)
    (hk : ∑ s, k s = StableArity.dimension g S) :
    I.integrate g S h (x * P.monomial g S h k) =
      D.scalar g S h x * I.integrate g S h (P.monomial g S h k) :=
  I.integrate_mul_top D h x _ (hk ▸ P.monomial_degree g S h k)

end AxiomaticGW.StableCurveIntegration

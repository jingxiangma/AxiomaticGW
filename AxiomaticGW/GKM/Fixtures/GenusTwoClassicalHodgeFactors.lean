/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicHodge
public import AxiomaticGW.GKM.GenusTwoHodgeProducts

/-! # The two normalized rank-two Hodge Euler factors for a toric tangent space -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalComparison
open GenusTwoLocalizationClass EquivariantCoefficients TensorProduct
noncomputable section

variable {C : StableCurveCohomology ℚ}
variable {K : Type*} [Field K] [CharZero K]

/-- A primary fixed-point insertion times the existing two normalized Hodge Euler factors. -/
def weightedFactors (D : HodgeClasses C) (a u v : K) : K ⊗[ℚ] (C.H 2 (Fin 1)) :=
  (a ⊗ₜ[ℚ] (1 : C.H 2 (Fin 1))) * hodgeFactor D 1 u * hodgeFactor D 1 v

/-- Coefficient transport from an abstract characteristic-zero field into the project's
explicit torus localization. It preserves the action of rational coefficients. -/
def coefficientMap (f : K →+* Coefficient) : K →ₗ[ℚ] Coefficient where
  toFun := f
  map_add' := f.map_add
  map_smul' q x := by
    change f (q • x) = q • f x
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact (ratCast_smul_eq ℚ Coefficient q (f x)).symm

/-- Apply only the supplied field map to a tensor, keeping its stable-curve class. -/
def mapFactors {V : Type*} [AddCommGroup V] [Module ℚ V] (f : K →+* Coefficient) :
    K ⊗[ℚ] V →ₗ[ℚ] Coefficient ⊗[ℚ] V :=
  TensorProduct.map (coefficientMap f) LinearMap.id

theorem mapFactors_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (f : K →+* Coefficient)
    (a : K) (v : V) : mapFactors f (a ⊗ₜ[ℚ] v) = (f a) ⊗ₜ[ℚ] v := rfl

/-- The geometric square and top Hodge vanishing reduce the product of the
original factors to the four remaining Chern monomials. -/
theorem weightedFactors_eq (D : HodgeClasses C) (H : D.Natural)
    (hs : (D.first 1 : C.H 2 (Fin 1)) ^ 2 = 2 * (D.second 1 : C.H 2 (Fin 1)))
    (a u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    weightedFactors D a u v =
      (a*u*v) ⊗ₜ[ℚ] (1 : C.H 2 (Fin 1)) +
      (-(a*(u+v))) ⊗ₜ[ℚ] (D.first 1 : C.H 2 (Fin 1)) +
      (a*(u*v)*(u⁻¹+v⁻¹)^2) ⊗ₜ[ℚ] (D.second 1 : C.H 2 (Fin 1)) +
      (-(a*(u⁻¹+v⁻¹))) ⊗ₜ[ℚ] ((D.first 1 : C.H 2 (Fin 1)) * D.second 1) := by
  let L : C.H 2 (Fin 1) := D.first 1
  let M : C.H 2 (Fin 1) := D.second 1
  have hLL : L*L = M+M := by simpa only [L, M, pow_two, two_mul] using hs
  have hMM : M*M = 0 := by simpa only [M, pow_two] using top_hodge_square_zero H 1
  have quad : a*(u*v)*(u⁻¹+v⁻¹)^2 = a*u*v⁻¹ + a + a + a*u⁻¹*v := by
    field_simp [hu, hv]
    ring
  rw [weightedFactors, hodgeFactor_eq, hodgeFactor_eq, quad]
  change (a ⊗ₜ[ℚ] (1 : C.H 2 (Fin 1))) * (u ⊗ₜ[ℚ] 1 - (1 : K) ⊗ₜ[ℚ] L + u⁻¹ ⊗ₜ[ℚ] M) *
    (v ⊗ₜ[ℚ] 1 - (1 : K) ⊗ₜ[ℚ] L + v⁻¹ ⊗ₜ[ℚ] M) =
      _ + (-(a*(u+v))) ⊗ₜ[ℚ] L + _ ⊗ₜ[ℚ] M + (-(a*(u⁻¹+v⁻¹))) ⊗ₜ[ℚ] (L*M)
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hLL, hMM, mul_comm M L,
    TensorProduct.tmul_zero, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.neg_tmul]
  abel

end
end AxiomaticGW.GKM.GenusTwoClassicalComparison

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.StableCurve

/-! # Products in the total codimension grading of a tensor product -/

@[expose] public section
namespace AxiomaticGW

open TensorProduct

/-- Products of homogeneous tensor classes add their total codimensions. -/
theorem mul_mem_tensorDegree {K : Type*} [CommRing K] (A B : EvenGradedAlgebra K) {i j : ℕ}
    {x y : A ⊗[K] B} (hx : x ∈ tensorDegree A B i) (hy : y ∈ tensorDegree A B j) :
    x * y ∈ tensorDegree A B (i + j) := by
  suffices h : tensorDegree A B i * tensorDegree A B j ≤ tensorDegree A B (i + j) from
    h (Submodule.mul_mem_mul hx hy)
  unfold tensorDegree
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, b, x₁, y₁, rfl, hx₁, hy₁, rfl⟩,
    _, ⟨c, d, x₂, y₂, rfl, hx₂, hy₂, rfl⟩, rfl⟩
  change (x₁ ⊗ₜ[K] y₁) * (x₂ ⊗ₜ[K] y₂) ∈ tensorDegree A B ((a + b) + (c + d))
  rw [Algebra.TensorProduct.tmul_mul_tmul, add_add_add_comm a b c d]
  exact tmul_mem_tensorDegree A B (SetLike.mul_mem_graded hx₁ hx₂) (SetLike.mul_mem_graded hy₁ hy₂)

end AxiomaticGW

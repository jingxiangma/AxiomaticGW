/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointUnitPairs

/-! # The three residual contractions of the five-point unit equation

Each partition of the old marks pairs the second-order signed metric
identity with two vectors. Keep the ordering of the flags when summing
over all pairs of colours.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

variable {K ι : Type*} [CommRing K] [Fintype ι]
    (g : ι → K) (L C : Matrix ι ι K)
    (adj : ∀ i j, g i * C i j + g j * C j i + ∑ k, g k * L k i * L k j = 0)

include adj

/-- Bilinear form of the quadratic symplectic identity for the signed inverse correction. -/
theorem paired_adjoint (x y : ι → K) :
    (∑ i, g i * ((∑ j, C i j * x j) * y i + (∑ j, C i j * y j) * x i +
      (∑ j, L i j * x j) * ∑ j, L i j * y j)) = 0 := by
  have swap :
      (∑ i, g i * ((∑ j, C i j * y j) * x i)) =
      ∑ i, ∑ j, g j * C j i * y i * x j := by
    rw [Finset.sum_comm (f := fun i j ↦ g j * C j i * y i * x j)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have sq :
      (∑ k, g k * ((∑ j, L k j * x j) * ∑ i, L k i * y i)) =
      ∑ i, ∑ j, (∑ k, g k * L k i * L k j) * y i * x j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [swap, sq]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h := congrArg (fun z ↦ z * y i * x j) (adj i j)
  simp only [add_mul, Finset.sum_mul, zero_mul] at h
  rw [← h]
  ring

/-- The smooth, one-edge and two-edge terms cancel
after inserting a unit. Each input can move with the Novikov parameter. -/
theorem sum_unit (b : ι → ℕ → Fin 5 → K)
    (h₀ : ∀ i, b i 0 0 = 1)
    (h₁ : ∀ i k, b i 1 k = -∑ j, L i j * b j 0 k)
    (h₂ : ∀ i k, b i 2 k = -∑ j, C i j * b j 0 k) :
    (∑ i, g i * smooth (∑ j, L i j) (∑ j, C i j) (b i)) +
    (∑ h, ∑ i, g i * branch (∑ j, L i j) (b i) (paired L b i) (paired C b i) h) +
    (∑ k, ∑ j, ∑ i, g i * fork (b i) (paired L b i) k j) = 0 := by
  have collapse (i) := collect (∑ j, L i j) (∑ j, C i j) (b i) (paired L b i) (paired C b i)
    (h₀ i) (by simp only [h₁, h₀, mul_one]) (by simp only [h₂, h₀, mul_one])
    (fun k ↦ by simp only [paired, h₀, one_mul, h₁, neg_neg])
    (fun k ↦ by simp only [paired, h₀, one_mul, h₂, neg_neg])
    (paired_comm L b i) (paired_comm C b i)
  have vanish (u v w z) :
      (∑ i, g i * split (b i) (paired L b i) (paired C b i) u v w z) = 0 :=
    paired_adjoint g L C adj (fun i ↦ b i 0 u * b i 0 v) (fun i ↦ b i 0 w * b i 0 z)
  conv_lhs =>
    lhs
    rhs
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    enter [2, k]
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add, collapse]
  simp only [mul_add, Finset.sum_add_distrib, vanish, add_zero]

end AxiomaticGW.GKM.GiventalFivePointUnitAlgebra

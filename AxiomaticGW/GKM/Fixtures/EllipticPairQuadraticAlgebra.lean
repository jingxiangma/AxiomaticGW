/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticTrace

/-! # Cancellation of diagonal terms in the elliptic contraction

The linear off-diagonal entries lie in a square-zero ideal. After summing the
nineteen contributions, this leaves a product of differences on each edge.
The second coefficient only needs its diagonal symplectic identity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairQuadraticTrace

variable {K ι : Type*} [CommRing K] [Fintype ι]
    (L C : Matrix ι ι K) (A B : ι → K) (i : ι)

private def difference : K :=
  ∑ j, L i j * ((A i - A j) * (B i - B j))

private def centered : K := ∑ j, L i j * (A j - A i)

private theorem expand_difference :
    difference L A B i = (∑ j, L i j) * A i * B i - (∑ j, L i j * A j) * B i -
      (∑ j, L i j * B j) * A i + ∑ j, L i j * A j * B j := by
  simp only [difference, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem expand_centered :
    centered L A i = (∑ j, L i j * A j) - (∑ j, L i j) * A i := by
  simp only [centered, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem regroup (t : K) :
    (∑ j, ((t * L i j + C i j) * A j * B j +
        12 * (L i i * L i j * A j * B j + L i j * L j i * A i * B j))) =
    (t + 12 * L i i) * (∑ j, L i j * A j * B j) + (∑ j, C i j * A j * B j) +
      12 * ∑ j, L i j * L j i * A i * B j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem group_contraction :
    contraction L C A B = ∑ i,
      (((∑ j, L i j) + 12 * L i i) * difference L A B i + difference C A B i +
        centered L A i * centered L B i +
        12 * (2 * C i i * A i * B i + ∑ j, L i j * L j i * A i * B j)) := by
  unfold contraction
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [regroup, expand_difference, expand_difference, expand_centered, expand_centered]
  ring

variable (h : ∀ i j k m, i ≠ j → k ≠ m → L i j * L k m = 0)
include h

private theorem centered_mul :
    centered L A i * centered L B i = 0 := by
  unfold centered
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hj : i = j
  · simp only [hj, sub_self, mul_zero, zero_mul]
  by_cases hk : i = k
  · simp only [hk, sub_self, mul_zero]
  rw [mul_mul_mul_comm, h i j i k hj hk, zero_mul]

private theorem row_difference :
    (∑ j, L i j) * difference L A B i = L i i * difference L A B i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · intro j _ hj
    unfold difference
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i = k
    · simp only [hk, sub_self, mul_zero]
    rw [← mul_assoc, h i j i k (Ne.symm hj) hk, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private theorem return_edge :
    (∑ j, L i j * L j i * A i * B j) = L i i ^ 2 * A i * B i := by
  rw [Finset.sum_eq_single i, pow_two]
  · intro j _ hj
    rw [h i j j i (Ne.symm hj) hj, zero_mul, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

private theorem square_entry [DecidableEq ι] (j : ι) :
    (L * L) i j = L i i * L i j + (if i = j then 0 else L i j * L j j) := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  split
  next hij =>
    subst j
    exact Finset.sum_eq_zero fun k hk ↦ h i k k i (Finset.mem_erase.mp hk).1.symm
      (Finset.mem_erase.mp hk).1
  next hij =>
    apply Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
    exact fun k hk hkj ↦ h i k k j (Finset.mem_erase.mp hk).1.symm hkj

/-- The off-diagonal square-zero relation kills the moving-frame cross terms.
The remaining column term cancels the right classical factor of the loop. -/
theorem reduce_contraction (Q : Matrix ι ι K)
    (hQ : ∀ i, 2 * Q i i = L i i ^ 2) :
    contraction L (Q - L * L) A B =
      ∑ i, ∑ j, (Q i j + (12 * L i i - L j j) * L i j) *
        ((A i - A j) * (B i - B j)) := by
  classical
  rw [group_contraction]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [centered_mul L A B i h, return_edge L A B i h, Matrix.sub_apply,
    square_entry L i h i, if_pos rfl, add_zero, add_mul, row_difference L A B i h]
  have hc : 2 * (Q i i - L i i * L i i) * A i * B i + L i i ^ 2 * A i * B i = 0 := by
    rw [mul_sub, hQ]
    ring
  rw [add_zero, hc, mul_zero, add_zero]
  simp only [difference, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, square_entry L i h j]
  split
  · subst j
    simp only [sub_self, mul_zero, add_zero]
  · ring

end AxiomaticGW.GKM.EllipticPairQuadraticTrace

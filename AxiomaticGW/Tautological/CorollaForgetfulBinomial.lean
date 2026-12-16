/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.CorollaForgetful
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finsupp.Indicator

/-! # Binomial coefficients for forgetting a kappa-decorated vertex

Selecting how many copies of each positive kappa index remain on the base is
equivalent to choosing a subvector of its finite exponent vector. This yields
the multiplicity used by the formal forgetful operation, including repeated
indices and the empty vertex decoration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.CorollaForgetful

private def choices (α : ℕ+ →₀ ℕ) :
    ↥(Finset.Iic α) ≃ ((i : ↥α.support) → Fin (α i.val + 1)) where
  toFun b i := ⟨b.val i, Nat.lt_succ_of_le ((Finset.mem_Iic.mp b.property) i)⟩
  invFun k := by
    refine ⟨Finsupp.indicator α.support (fun i hi ↦ (k ⟨i, hi⟩).val), Finset.mem_Iic.mpr ?_⟩
    intro i
    by_cases hi : i ∈ α.support
    · rw [Finsupp.indicator_of_mem hi]
      exact Nat.le_of_lt_succ (k ⟨i, hi⟩).isLt
    · rw [Finsupp.indicator_of_notMem hi]
      exact Nat.zero_le _
  left_inv b := by
    apply Subtype.ext
    ext i
    change Finsupp.indicator α.support (fun j _ ↦ b.val j) i = b.val i
    by_cases hi : i ∈ α.support
    · exact Finsupp.indicator_of_mem hi _
    · rw [Finsupp.indicator_of_notMem hi]
      exact (Finsupp.notMem_support_iff.mp
        (fun h ↦ hi (Finsupp.support_mono (Finset.mem_Iic.mp b.property) h))).symm
  right_inv k := by
    funext i
    apply Fin.ext
    change Finsupp.indicator α.support (fun j hj ↦ (k ⟨j, hj⟩).val) i = (k i).val
    rw [Finsupp.indicator_of_mem i.property]

/-- Multiply the binary expansions of all positive kappa indices. A vector
`β ≤ α` selects precisely the factors assigned to `X`; its exact coefficient
is the product of their individual binomial coefficients. -/
theorem binomial {A : Type*} [CommSemiring A] (α : ℕ+ →₀ ℕ) (X Y : ℕ+ → A) :
    α.prod (fun i n ↦ (X i + Y i) ^ n) = ∑ β ∈ Finset.Iic α,
      (multiplicity α β : A) * β.prod (fun i n ↦ X i ^ n) *
        (α - β).prod (fun i n ↦ Y i ^ n) := by
  classical
  let piece (i : ↥α.support) (n : Fin (α i.val + 1)) :=
    X i ^ n.val * Y i ^ (α i - n.val) * (α i).choose n.val
  have local_sum (i : ↥α.support) : (X i + Y i) ^ α i = ∑ n, piece i n := by
    rw [add_pow]
    exact (Fin.sum_univ_eq_sum_range (fun n ↦ X i ^ n * Y i ^ (α i - n) * (α i).choose n) _).symm
  rw [Finsupp.prod, ← Finset.prod_coe_sort, Finset.prod_congr rfl (fun i _ ↦ local_sum i),
    Fintype.prod_sum, ← Finset.sum_coe_sort (Finset.Iic α) _]
  symm
  apply Fintype.sum_equiv (choices α)
  intro β
  have hle := Finset.mem_Iic.mp β.property
  have hx := β.val.prod_of_support_subset (Finsupp.support_mono hle)
    (fun i n ↦ X i ^ n) (fun i _ ↦ pow_zero _)
  have hy := (α - β.val).prod_of_support_subset
    (Finsupp.support_mono (tsub_le_self : α - β.val ≤ α)) (fun i n ↦ Y i ^ n)
    (fun i _ ↦ pow_zero _)
  rw [hx, hy, multiplicity, Nat.cast_prod]
  change _ = ∏ i : ↥α.support,
    X i ^ β.val i * Y i ^ (α i - β.val i) * (α i).choose (β.val i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finsupp.tsub_apply]
  rw [Finset.prod_coe_sort α.support (fun i ↦ X i ^ β.val i),
    Finset.prod_coe_sort α.support (fun i ↦ Y i ^ (α i - β.val i)),
    Finset.prod_coe_sort α.support (fun i ↦ ((α i).choose (β.val i) : A))]
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

end AxiomaticGW.CorollaForgetful

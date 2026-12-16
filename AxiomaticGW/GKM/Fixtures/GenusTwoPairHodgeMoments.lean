/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ExceptionalGenusTwoVertexValues
public import AxiomaticGW.GKM.GenusTwoLocalizationVertex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Hodge moments at a genus-two vertex with two markings and no flags

The four nonzero Hodge sectors have total cotangent powers two through five.
Within each sector the smaller cotangent power specifies the ordered pair up
to symmetry. The two indices of total Hodge degree two give λ₂ and λ₁².
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoPairHodgeMoments
open GenusTwoVertexHodgeReduction GenusTwoLocalizationVertex
open ExceptionalGenusTwoVertexValues (seed)

/-- The λ₁λ₂, λ₂, λ₁ and unit moments in ascending order of total cotangent degree.
The denominator 5760 is common to all two-marked integrals in these four sectors. -/
def coefficient (a b : ℕ) : ℚ :=
  (match a + b, min a b with
  | 2, 0 => 2 | 2, 1 => 6
  | 3, 0 => 7 | 3, 1 => 21
  | 4, 0 => 12 | 4, 1 => 36 | 4, 2 => 50
  | 5, 0 => 5 | 5, 1 => 15 | 5, 2 => 29
  | _, _ => 0) / 5760

/-- Multiplier of the tabulated moment for the indicated Hodge indices.
The rank-two Hodge square λ₁² contributes twice λ₂. -/
def multiplicity (d : ℕ) (i j : Fin 3) : ℚ :=
  if d + i.val + j.val = 5 ∧ (i ≠ 2 ∨ j ≠ 2) then
    if i = 1 ∧ j = 1 then 2 else 1
  else 0

/-- Exact two-marked Hodge moments derived from the original eight-seed reduction. -/
theorem evaluate_eq (i j : Fin 3) (hij : i ≤ j) (a b : ℕ) :
    evaluate seed i j hij [a,b] = multiplicity (a + b) i j * coefficient a b := by
  by_cases hd : a + b + i.val + j.val = 5
  · have table : ∀ (u v : Fin 6) (k l : Fin 3) (h : k ≤ l),
        evaluate seed k l h [u.val, v.val] =
          multiplicity (u.val + v.val) k l * coefficient u.val v.val := by decide +kernel
    exact table ⟨a, by omega⟩ ⟨b, by omega⟩ i j hij
  · rw [evaluate, dif_neg (by simpa only [List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] using hd)]
    simp only [multiplicity, hd, false_and, if_false, zero_mul]

/-- The coefficient is independent of the order of the two labelled markings. -/
theorem coefficient_swap (a b : ℕ) : coefficient a b = coefficient b a := by
  rw [coefficient, Nat.add_comm a b, min_comm a b, ← coefficient]

variable {K : Type*} [Field K]

/-- The signed tangent Laurent monomial sum in each surviving Hodge degree. -/
def tangentFactor (d : ℕ) (u v : K) : K :=
  match d with
  | 2 => -(u⁻¹ + v⁻¹)
  | 3 => u * v⁻¹ + 2 + v * u⁻¹
  | 4 => -(u + v)
  | 5 => u * v
  | _ => 0

/-- Signed tangent contribution at a fixed point, before the two insertions.
The two parameters are the signed tangent characters in the original vertex convention. -/
noncomputable def weight (a b : ℕ) (u v : K) : K :=
  (coefficient a b : K) * tangentFactor (a + b) u v

/-- Only total cotangent degrees two through five can contribute. -/
theorem weight_zero (a b : ℕ) (u v : K) (h : a + b < 2 ∨ 5 < a + b) :
    weight a b u v = 0 := by
  rw [weight, show tangentFactor (a + b) u v = 0 by
    unfold tangentFactor
    split <;> first | rfl | omega, mul_zero]

/-- Exchanging the markings preserves the complete signed contribution. -/
theorem weight_swap_marks (a b : ℕ) (u v : K) : weight a b u v = weight b a u v := by
  rw [weight, coefficient_swap a b, Nat.add_comm a b, ← weight]

private theorem no_flags (a b : ℕ) (i j : Fin 3) :
    profiles 0 [a,b] i j = if a + b + i.val + j.val = 5 then Finset.univ else ∅ := by
  ext k
  rw [mem_profiles]
  simp only [List.sum_cons, List.sum_nil, add_zero, Fintype.sum_empty, List.length_cons,
    List.length_nil]
  split_ifs <;> simp_all only [Finset.mem_univ, Finset.notMem_empty, iff_true, iff_false] <;> omega

private theorem row (a b : ℕ) (u v : K) (flag : Fin 0 → K) (i j : Fin 3) :
    (∑ k ∈ profiles 0 [a,b] i j,
      (((-1 : ℚ) ^ (i.val + j.val) *
        evaluate seed (min i j) (max i j) min_le_max ([a,b] ++ List.ofFn k) : ℚ) : K) *
        (u ^ ((1 : ℤ)-i.val) * v ^ ((1 : ℤ)-j.val) * ∏ s, (flag s)^(-(k s : ℤ)-1))) =
    (((-1 : ℚ) ^ (i.val + j.val) * multiplicity (a + b) i j * coefficient a b : ℚ) : K) *
      (u ^ ((1 : ℤ)-i.val) * v ^ ((1 : ℤ)-j.val)) := by
  rw [no_flags]
  simp only [List.ofFn_zero, List.append_nil, Fintype.prod_empty, mul_one, evaluate_eq]
  have symm_mult : multiplicity (a + b) (min i j) (max i j) = multiplicity (a + b) i j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      simp only [multiplicity, Nat.add_right_comm (a + b) j.val i.val,
        @or_comm (j ≠ 2) (i ≠ 2), @and_comm (j = 1) (i = 1)]
  rw [symm_mult]
  split_ifs with h
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul, mul_assoc]
  · simp only [Finset.sum_empty, multiplicity, h, false_and, if_false, mul_zero, zero_mul,
      Rat.cast_zero]

/-- The original localization reduction without flags equals the four explicit tangent formulas. -/
theorem reduced_eq_weight [CharZero K] (a b : ℕ) (u v : K) (flag : Fin 0 → K) :
    reduced seed [a,b] u v flag = weight a b u v := by
  simp only [reduced, source, row]
  simp only [Rat.cast_mul]
  unfold weight
  generalize a + b = d
  by_cases hd : d ≤ 5
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    interval_cases d <;>
      norm_num [Fin.sum_univ_three, multiplicity, tangentFactor, h01, h02, h02.symm,
        h12, h12.symm] <;> ring
  · have hm (i j : Fin 3) : multiplicity d i j = 0 := by
      simp only [multiplicity, show d + i.val + j.val ≠ 5 by omega, false_and, if_false]
    have ht : tangentFactor d u v = 0 := by
      unfold tangentFactor
      split <;> first | rfl | omega
    simp only [hm, Rat.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero, ht]

end AxiomaticGW.GKM.GenusTwoPairHodgeMoments

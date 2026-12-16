/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.GenusTwoLocalizationClass

/-! # Cotangent tests of partial one-marked genus-two comparisons

A test of degree r sees only codimensions through 4 − r, including the
complementary codimension when the total degree is exactly four.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTest

open GenusTwoLocalizationClass (stable)
open HirzebruchTwoMarkedDegree (part part_eq)

variable {R : Type} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    (P : PsiClasses C)

local notation "M" => C.H 2 (Fin 1)
local notation "test" => P.monomial 2 (Fin 1) (stable 1)
local notation "pr₀" => EvenGradedAlgebra.projZeroAlgHom M

private theorem truncate_mul (v : M) (m r : ℕ) (hr : 4 ≤ m + r) :
    v * test (fun _ ↦ r) =
      (∑ n ∈ Finset.range (m+1), part n v) * test (fun _ ↦ r) := by
  have hd : test (fun _ ↦ r) ∈ (M).degree r := by
    simpa only [Fin.sum_univ_one] using P.monomial_degree 2 (Fin 1) (stable 1) (fun _ ↦ r)
  induction v using DirectSum.Decomposition.inductionOn (M).degree with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add v z hv hz =>
    simp only [map_add, Finset.sum_add_distrib, add_mul, hv, hz]
  | @homogeneous d v =>
    simp only [fun n ↦ part_eq n v.property, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff]
    split
    · rfl
    · rw [zero_mul]
      exact C.eq_zero_of_dimension_lt 2 _ (stable 1) (d+r) _
        (SetLike.mul_mem_graded v.property hd) (by change 4 < d+r; omega)

/-- Equality through codimension m suffices for equality after multiplication
by any cotangent monomial of complementary or higher degree. -/
theorem mul_psi {v z : M} {m : ℕ}
    (he : ∀ n ≤ m, part n v = part n z) (r : ℕ) (hr : 4 ≤ m + r) :
    v * test (fun _ ↦ r) = z * test (fun _ ↦ r) := by
  rw [truncate_mul P v m r hr, truncate_mul P z m r hr]
  exact congrArg (· * test (fun _ ↦ r))
    (Finset.sum_congr rfl fun n hn ↦ he n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

/-- The fundamental component and the divisors determine all powers from three onwards. -/
theorem mul_psi_linear {v z : M} (h0 : pr₀ v = pr₀ z) (h1 : part 1 v = part 1 z)
    (r : ℕ) (hr : 3 ≤ r) :
    v * test (fun _ ↦ r) = z * test (fun _ ↦ r) := by
  apply mul_psi P (m := 1) _ r (by omega)
  intro n hn
  interval_cases n
  · exact congrArg Subtype.val h0
  · exact h1

end AxiomaticGW.GKM.HirzebruchTwoMarkedTest

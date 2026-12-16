/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairStabilization

/-! # Iterating the two labelled elliptic descendant corrections

At primitive curve degree at most one marking can carry a positive tail.
Transfer the first marking with the second power held fixed, then transfer
the second marking on the remaining class. Each tail consumes one power
in addition to the exponent of its calibration column.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairIteration
open EquivariantCoefficients
open EllipticPairStabilization (stable)

/-- Recover a sequence from its initial value and the difference between an
increment and multiplication by the stabilized cotangent. -/
theorem transfer {R : Type*} [Ring R] (v t : ℕ → R) (ψ : R)
    (step : ∀ n, v (n + 1) - v n * ψ = t n) (n : ℕ) :
    v n = v 0 * ψ ^ n + ∑ k ∈ Finset.range n, t k * ψ ^ (n - 1 - k) := by
  induction n with
  | zero => rw [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [sub_eq_iff_eq_add'.mp (step n), ih, add_mul, mul_assoc, ← pow_succ, Finset.sum_mul,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, ← add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    have he : n - 1 - k + 1 = n - k := by
      have := Finset.mem_range.mp hk
      omega
    rw [mul_assoc, ← pow_succ, he]

variable {C : StableCurveCohomology Coefficient} (P : PsiClasses C)

/-- The unshifted class with both ancestor powers, followed by the full
calibration sum at each of the two labelled markings. -/
def calibrated (D₀ : C.H 1 (Fin 2)) (A B : ℕ → C.H 1 (Fin 2)) (a b : ℕ) : C.H 1 (Fin 2) :=
  D₀ * P.monomial 1 _ stable ![a, b] +
    (∑ k ∈ Finset.range a, A k * P.monomial 1 _ stable ![a - 1 - k, b]) +
    (∑ k ∈ Finset.range b, B k * P.monomial 1 _ stable ![a, b - 1 - k])

/-- Iterating both one-step identities recovers the class at arbitrary powers.
The second identity is needed only when the first power is zero. -/
theorem iterate (D : ℕ → ℕ → C.H 1 (Fin 2)) (A B : ℕ → C.H 1 (Fin 2))
    (h0 : ∀ a b, D (a + 1) b - D a b * P.psi 1 _ stable 0 =
      A a * P.monomial 1 _ stable ![0, b])
    (h1 : ∀ b, D 0 (b + 1) - D 0 b * P.psi 1 _ stable 1 =
      B b * P.monomial 1 _ stable ![0, 0]) (a b : ℕ) :
    D a b = calibrated P (D 0 0) A B a b := by
  have first := transfer (fun k ↦ D k b) (fun k ↦ A k * P.monomial 1 _ stable ![0, b])
    (P.psi 1 _ stable 0) (fun k ↦ h0 k b) a
  have second := transfer (D 0) (fun k ↦ B k * P.monomial 1 _ stable ![0, 0])
    (P.psi 1 _ stable 1) h1 b
  rw [first, second, calibrated, add_mul, Finset.sum_mul, add_right_comm]
  simp only [PsiClasses.monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, one_mul, mul_one, mul_assoc,
    mul_comm (P.psi 1 _ stable 1 ^ _) (P.psi 1 _ stable 0 ^ _)]

end AxiomaticGW.GKM.EllipticPairIteration

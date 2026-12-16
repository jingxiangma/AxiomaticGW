/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairForget
public import AxiomaticGW.GKM.Fixtures.EllipticPairTail

/-! # A cotangent increment on one oriented wall

The stable rational tail disappears, one split distribution cancels,
and the other loses its smoothing pole. Forgetting the flag supplies
the negative coincident correction only at initial power zero.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EllipticPairForget (retained)
open StableBridgeLocalization (flag)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (L : Geometry U F N P)
    (y : C.H 1 (Fin 2)) (x : C.H 1 (Option (Fin 0))) (w : Coefficientˣ)
    (E A A' B B' : Coefficient) (a b : ℕ)

/-- The four distributions for one orientation, in original label order.
Primes denote evaluations at the opposite endpoint. -/
def wallSum : C.H 1 (Fin 2) :=
  attach F P a b ((E * (A' * B') * (-(w : Coefficient))⁻¹) • x) +
  ((E * (A' * B) * (w : Coefficient)^a) •
    (y * (P.monomial 1 _ stable ![0,b] * flag P stable 0 w)) +
  ((E * (A * B') * (w : Coefficient)^b) •
    (y * (P.monomial 1 _ stable ![a,0] * flag P stable 1 w)) +
  (E * (A * B) * -(w : Coefficient)) • retained U P y ![a,b] w))

private theorem first (m n : ℕ) :
    (![m+1,n] : Fin 2 → ℕ) = ![m,n] + Pi.single 0 1 := by
  funext i
  fin_cases i <;> rfl

private theorem second (m n : ℕ) :
    (![m,n+1] : Fin 2 → ℕ) = ![m,n] + Pi.single 1 1 := by
  funext i
  fin_cases i <;> rfl

private theorem near (k : Coefficient) (d : Fin 2 → ℕ) (i j : Fin 2) :
    k • (y * (P.monomial 1 _ stable (d + Pi.single i 1) * flag P stable j w)) -
      k • (y * (P.monomial 1 _ stable d * flag P stable j w)) * P.psi 1 _ stable i = 0 := by
  rw [P.monomial_add, P.monomial_single, pow_one, smul_mul_assoc, sub_eq_zero]
  congr 1
  ac_rfl

private theorem far (k : Coefficient) (d : Fin 2 → ℕ) (i : Fin 2) (m : ℕ) :
    (k * (w : Coefficient)^(m+1)) • (y * (P.monomial 1 _ stable d * flag P stable i w)) -
      (k * (w : Coefficient)^m) • (y * (P.monomial 1 _ stable d * flag P stable i w)) *
        P.psi 1 _ stable i =
    (k * (w : Coefficient)^m) • (y * P.monomial 1 _ stable d) := by
  rw [pow_succ, ← mul_assoc, ← smul_smul, smul_mul_assoc, ← smul_sub, flag_step]

include L in
private theorem both (k : Coefficient) (d : Fin 2 → ℕ) (i : Fin 2) :
    (k * -(w : Coefficient)) • retained U P y (d + Pi.single i 1) w -
      (k * -(w : Coefficient)) • retained U P y d w * P.psi 1 _ stable i =
    (-(k * 0 ^ d i)) • (y * P.monomial 1 _ stable d) := by
  rw [smul_mul_assoc, ← smul_sub, EllipticPairForget.step U F N P L]
  split_ifs with h
  · rw [h, pow_zero, mul_one, smul_smul, mul_neg, neg_mul, mul_assoc,
      mul_inv_cancel₀ w.ne_zero, mul_one]
  · rw [zero_pow h, mul_zero, neg_zero, zero_smul, smul_zero]


include L in
/-- Increase the first cotangent power with the second fixed. -/
theorem wall_first :
    wallSum U F P y x w E A A' B B' (a+1) b -
      wallSum U F P y x w E A A' B B' a b * P.psi 1 _ stable 0 =
    (E * ((w : Coefficient)^a * A' - 0^a * A) * B) • (y * P.monomial 1 _ stable ![0,b]) := by
  simp only [wallSum, add_mul, add_sub_add_comm, attach_first_succ, attach_mul_psi,
    zero_add, first, near, far, both U F N P L, Matrix.cons_val_zero]
  cases a with
  | zero =>
    rw [← add_smul]
    congr 1
    ring
  | succ a =>
    rw [zero_pow (Nat.succ_ne_zero a), mul_zero, neg_zero, zero_smul, add_zero, zero_mul,
      sub_zero]
    congr 1
    ring

include L in
/-- Increase the second cotangent power, preserving the order of the two states. -/
theorem wall_second :
    wallSum U F P y x w E A A' B B' a (b+1) -
      wallSum U F P y x w E A A' B B' a b * P.psi 1 _ stable 1 =
    (E * ((w : Coefficient)^b * B' - 0^b * B) * A) • (y * P.monomial 1 _ stable ![a,0]) := by
  simp only [wallSum, add_mul, add_sub_add_comm, attach_second_succ, attach_mul_psi,
    zero_add, second, near, far, both U F N P L, Matrix.cons_val_one, Matrix.cons_val_zero]
  cases b with
  | zero =>
    rw [← add_smul]
    congr 1
    ring
  | succ b =>
    rw [zero_pow (Nat.succ_ne_zero b), mul_zero, neg_zero, zero_smul, add_zero, zero_mul,
      sub_zero]
    congr 1
    ring

end AxiomaticGW.GKM.EllipticPairHodge

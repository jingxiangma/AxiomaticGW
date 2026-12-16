/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStepWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairDiagonal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPrimitiveWall
import AxiomaticGW.GKM.Fixtures.EllipticPairTail

/-! # Evaluation of the residual class after one exceptional-wall increment

At zero remaining power the residual splits into a complete attachment
and a primitive cover with one raised state. Incrementing the remaining
label cancels the smoothing pole and contributes the coincident section,
leaving the two independently raised states on the degree-zero vertex.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry)
open EllipticPairHodge (attach_mul_psi flag_step)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (L : Geometry U F N P)
    (z : Coefficientˣ) (t A A' B B' : Coefficient)

local notation "w" => (z : Coefficient)
local notation "h" => ((w + t) / (w * t))
local notation "V" => C.H 1 (Fin 2)

/-- The marked power b is retained at j after the increment at i.
The labels specify which split placement receives each endpoint value. -/
def residual (i j : Fin 2) (a b : ℕ) : V :=
  let d := Pi.single j b
  let M := P.monomial 1 _ stable d
  wallIncrement w t A A' B B' a b (wallNumerator N w t * M)
    (bothPower U N P h z d) (split N P h z i * M) (split N P h z j) (tail F N P h z)

/-- First-label increment with the second label primary. -/
theorem residual_first (a : ℕ) :
    residual U F N P z t A A' B B' 0 1 a 0 =
      (raisedTwo w t A A' a * B) • wallNumerator N w t +
      simpleWall U F N P z t (raisedOne w t A A' a)
        (raisedOne (-w) (t + w) A' A a) B B' := by
  simp only [residual, wallIncrement, Pi.single_zero, pow_zero, mul_one,
    simpleWall, edgeScale, bothPower_zero]
  simp only [Pi.zero_def, P.monomial_zero, mul_one]

/-- Second-label increment, with the split placements in their original order. -/
theorem residual_second (a : ℕ) :
    residual U F N P z t A A' B B' 1 0 a 0 =
      (raisedTwo w t A A' a * B) • wallNumerator N w t +
      simpleWall U F N P z t B B' (raisedOne w t A A' a)
        (raisedOne (-w) (t + w) A' A a) := by
  simp only [residual, wallIncrement, Pi.single_zero, pow_zero, mul_one,
    simpleWall, edgeScale, bothPower_zero]
  simp only [Pi.zero_def, P.monomial_zero, mul_one]
  rw [mul_comm (raisedOne _ _ A' A _) B', mul_comm (raisedOne _ _ A' A _) B,
    mul_comm (raisedOne _ _ A A' _) B',
    mul_right_comm (-w) _ B, add_right_comm _ (_ • split _ _ _ _ 1)]

variable {U F N P}

include L in
/-- Incrementing the remaining label gives the product of the two primitive
attachments times the same normalized elliptic vertex. -/
theorem residual_step (i j : Fin 2) (a b : ℕ) :
    residual U F N P z t A A' B B' i j a (b+1) -
      residual U F N P z t A A' B B' i j a b * P.psi 1 _ stable j =
      (raisedOne w t A A' a * raisedOne w t B B' b) • wallNumerator N w t := by
  have he : Function.update (Pi.single j b : Fin 2 → ℕ) j 0 = 0 := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, Pi.zero_apply]
    rw [Function.update_of_ne hk, Pi.single_eq_of_ne hk, Pi.zero_apply]
  have hb := bothPower_step L h z (Pi.single j b) j
  rw [Pi.single_eq_same, he, Pi.zero_def, P.monomial_zero, mul_one, ← wallNumerator] at hb
  have hs := flag_step P (wallNumerator N w t) (fun _ ↦ 0) z j
  rw [P.monomial_zero, one_mul, mul_one, wallNumerator, ← split, ← wallNumerator] at hs
  simp only [residual, wallIncrement, Pi.single_add, P.monomial_add, P.monomial_single,
    pow_one, add_mul, smul_mul_assoc, add_sub_add_comm, ← smul_sub, ← mul_assoc,
    sub_self, smul_zero, zero_add, tail, attach_mul_psi, zero_pow (Nat.succ_ne_zero b),
    mul_zero, zero_smul]
  rw [hb, pow_succ, ← mul_assoc, ← smul_smul, ← smul_sub, hs, smul_smul, ← add_smul,
    smul_smul]
  congr 1
  conv_rhs =>
    arg 2
    unfold raisedOne
  field_simp [z.ne_zero]
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

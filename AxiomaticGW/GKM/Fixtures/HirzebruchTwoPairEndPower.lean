/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOneFlag
import AxiomaticGW.GKM.EllipticPairForget
import AxiomaticGW.GKM.Fixtures.EllipticPairTail

/-! # Original cotangents on a one-flag elliptic end of the exceptional double

A retained pair uses both cotangents before forgetting the smoothing flag.
In a split placement the distal label replaces that flag. Its original
cotangent is the moving tip character, or zero on a trivalent component.
The other label is already on the elliptic end.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open EllipticPairHodge (attach attach_mul_psi flag_step)
open StableBridgeLocalization (flag)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "λ₁" => ellipticBoundary N stable
local notation "V" => C.H 1 (Fin 2)

/-- In slots 0 and 4 both marked cotangents live upstairs. -/
def bothPower (h : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) : V :=
  U.push 1 _ stable ((1 - h • ellipticBoundary N stable.option) *
    (P.monomial 1 _ stable.option (fun m ↦ m.elim 0 d) * flag P stable.option none z))

/-- In the split placements only the label distinct from i contributes a
cotangent on the elliptic vertex. The distal cotangent contributes v. -/
def splitPower (h : Coefficient) (z : Coefficientˣ) (i : Fin 2) (v : Coefficient)
    (d : Fin 2 → ℕ) : V :=
  v ^ d i • (split N P h z i * P.monomial 1 _ stable (Function.update d i 0))

/-- Both markings lie away from the elliptic end. After stabilization
they are on one trivalent rational component. -/
def tailPower (h : Coefficient) (z : Coefficientˣ) (v u : Coefficient) (d : Fin 2 → ℕ) : V :=
  (v ^ d 0 * u ^ d 1) • tail F N P h z

section
variable (h : Coefficient) (z : Coefficientˣ)

@[simp] theorem bothPower_zero : bothPower U N P h z 0 = both U N P h z := by
  have hz : (fun m : Option (Fin 2) ↦ m.elim (0 : ℕ) 0) = 0 := by
    funext m
    cases m <;> rfl
  rw [bothPower, hz, Pi.zero_def, P.monomial_zero, one_mul, both]

@[simp] theorem splitPower_zero (i : Fin 2) (v : Coefficient) :
    splitPower N P h z i v 0 = split N P h z i := by
  have hz : Function.update (0 : Fin 2 → ℕ) i 0 = 0 := Function.update_eq_self i 0
  rw [splitPower, hz, Pi.zero_def, P.monomial_zero, mul_one, pow_zero, one_smul]

@[simp] theorem tailPower_zero (v u : Coefficient) :
    tailPower F N P h z v u 0 = tail F N P h z := by
  rw [tailPower, Pi.zero_apply, Pi.zero_apply, pow_zero, pow_zero, one_mul, one_smul]

end

section
variable {U F N P} (L : Geometry U F N P)

include L in
/-- The coincident section contributes only at initial power zero.
Its constant smoothing term has the positive inverse tangent weight. -/
theorem bothPower_step (h : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) (i : Fin 2) :
    bothPower U N P h z (d + Pi.single i 1) - bothPower U N P h z d * P.psi 1 _ stable i =
      (0 ^ d i * (z : Coefficient)⁻¹) •
        ((1 - h • λ₁) * P.monomial 1 _ stable (Function.update d i 0)) := by
  have step := EllipticPairForget.step U F N P L i (1 - h • λ₁) d z
  simp only [EllipticPairForget.retained, map_sub, map_one, map_smul,
    EllipticPairVolumes.forget F N L.G] at step
  rw [bothPower, bothPower, step]
  by_cases hi : d i = 0
  · have hd : Function.update d i 0 = d := by rw [← hi, Function.update_eq_self]
    rw [if_pos hi, hi, hd, pow_zero, one_mul]
  rw [if_neg hi, zero_pow hi, zero_mul, zero_smul]

end

/-- A stable label in a split placement has no correction. At the distal
label the discrepancy cancels the pole if its moving weight equals z. -/
theorem splitPower_step (h : Coefficient) (z : Coefficientˣ) (i : Fin 2) (v : Coefficient)
    (d : Fin 2 → ℕ) (j : Fin 2) :
    splitPower N P h z i v (d + Pi.single j 1) - splitPower N P h z i v d * P.psi 1 _ stable j =
      if j = i then v ^ d i • (((1 - h • λ₁) + (v - (z : Coefficient)) • split N P h z i) *
        P.monomial 1 _ stable (Function.update d i 0)) else 0 := by
  by_cases hj : j = i
  · subst j
    have hd : Function.update (d + Pi.single i 1) i 0 = Function.update d i 0 := by
      funext k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne hk, Function.update_of_ne hk, Pi.add_apply,
        Pi.single_eq_of_ne hk, add_zero]
    have step := flag_step P (1 - h • λ₁) (fun _ ↦ 0) z i
    rw [P.monomial_zero, one_mul, mul_one, ← split] at step
    have hv : v • split N P h z i - split N P h z i * P.psi 1 _ stable i =
        (1 - h • λ₁) + (v - (z : Coefficient)) • split N P h z i := by
      rw [sub_smul, ← step]
      abel
    rw [if_pos rfl, splitPower, splitPower, hd, Pi.add_apply, Pi.single_eq_same, pow_succ,
      ← smul_smul, smul_mul_assoc, ← smul_sub, ← hv, sub_mul, smul_mul_assoc,
      mul_right_comm (split N P h z i) (P.psi _ _ _ _)]
  · have hd : Function.update (d + Pi.single j 1) i 0 =
        Function.update d i 0 + Pi.single j 1 := by
      funext k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, Pi.add_apply, Function.update_self,
          Pi.single_eq_of_ne (Ne.symm hj), add_zero]
      rw [Function.update_of_ne hk, Pi.add_apply, Pi.add_apply, Function.update_of_ne hk]
    rw [if_neg hj, splitPower, splitPower, hd, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj),
      add_zero, P.monomial_add, P.monomial_single, pow_one, smul_mul_assoc, mul_assoc,
      sub_self]

/-- Every ancestor cotangent vanishes on the trivalent rational tail.
Only the moving cotangent character of the selected label remains. -/
theorem tailPower_step (h : Coefficient) (z : Coefficientˣ) (v u : Coefficient)
    (d : Fin 2 → ℕ) (i : Fin 2) :
    tailPower F N P h z v u (d + Pi.single i 1) - tailPower F N P h z v u d * P.psi 1 _ stable i =
      (![v, u] i * (v ^ d 0 * u ^ d 1)) • tail F N P h z := by
  rw [tailPower, tailPower, smul_mul_assoc, tail, attach_mul_psi, smul_zero, sub_zero]
  congr 1
  fin_cases i <;>
    simp +decide only [Pi.add_apply, Pi.single_apply, Matrix.cons_val_zero',
      Matrix.cons_val_succ', ↓reduceIte, add_zero, pow_succ] <;> ring

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResidual

/-! # Cotangent differences in the exceptional graph sum

Write a collision at an initial zero power as a factor of zero to that
power. The double collision contributes also at power one. This convention
lets the stable and moving sources enter the same polynomial identity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (h : Coefficient) (z : Coefficientˣ)

local notation "D" => (1 - h • ellipticBoundary N stable)
local notation "w" => (z : Coefficient)
local notation "M" => P.monomial 1 _ stable

include L

theorem retained_eq_bothPower (d : Fin 2 → ℕ) :
    EllipticPairForget.retained U P D d z = bothPower U N P h z d := by
  rw [EllipticPairForget.retained, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  rfl

/-- Normalize the section contributions in the same coordinates as the
one-edge terms. The second summand is the two-flag collision at power one. -/
theorem center_difference (d : Fin 2 → ℕ) (i : Fin 2) :
    let b := Function.update d i 0
    starCenterPower U N P h z (d + Pi.single i 1) -
      starCenterPower U N P h z d * P.psi 1 _ stable i =
      (0 : Coefficient) ^ d i • ((2 * w⁻¹) • bothPower U N P h z b +
        (2 * (w⁻¹)^3) • (D * M b)) +
        ((if d i = 1 then 1 else 0 : Coefficient) * (w⁻¹)^2) • (D * M b) := by
  dsimp only
  rw [starCenterPower_step L, retained_eq_bothPower L]
  by_cases hi : d i = 0
  · have hd : Function.update d i 0 = d := by rw [← hi, Function.update_eq_self]
    rw [hd, hi, if_pos rfl, if_neg Nat.zero_ne_one, pow_zero, one_smul, zero_mul,
      zero_smul, add_zero]
  rw [if_neg hi, zero_pow hi, zero_smul, zero_add]
  split <;> simp only [one_mul, zero_mul, zero_smul]

/-- A mark on the center can meet the unmarked leaf, while the other
mark is moving. Its full signed power is retained. -/
theorem kept_difference (j : Fin 2) (d : Fin 2 → ℕ) (i : Fin 2) (hij : i ≠ j) :
    starRetainedPower U N P h z j (d + Pi.single i 1) -
      starRetainedPower U N P h z j d * P.psi 1 _ stable i =
      (0^d i * (w^d j * w⁻¹)) • split N P h z j := by
  rw [starRetainedPower_step L h z j d i hij]
  split_ifs with hi
  · rw [hi, pow_zero, one_mul, split]
  rw [zero_pow hi, zero_mul, zero_smul]

omit L in
/-- The other old label is the sole residual cotangent. -/
theorem erase_power (d : Fin 2 → ℕ) (i j : Fin 2) (hij : i ≠ j) :
    Function.update d i 0 = Pi.single j (d j) := by
  funext k
  rcases show k = i ∨ k = j by omega with rfl | rfl
  · rw [Function.update_self, Pi.single_eq_of_ne hij]
  rw [Function.update_of_ne hij.symm, Pi.single_eq_same]

omit L in
theorem middle_collision {Z : StrataRealization C 1 (Fin 2)}
    {W : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z W)
    (J : Geometry G.forget G.sep G.irr G.psi)
    (d : Fin 2 → ℕ) (i j : Fin 2) (hij : i ≠ j) :
    middlePower G.forget G.sep G.irr G.psi h z (d + Pi.single i 1) -
      middlePower G.forget G.sep G.irr G.psi h z d * G.psi.psi 1 _ stable i =
      (0^d i * 0^d j * (1 / (-w)^2)) • tail G.sep G.irr G.psi h z := by
  rw [middlePower_step G J]
  by_cases hi : d i = 0
  · by_cases hj : d j = 0
    · have hd : d = 0 := by
        funext k
        rcases show k = i ∨ k = j by omega with h | h
        · rw [h, hi, Pi.zero_apply]
        rw [h, hj, Pi.zero_apply]
      rw [if_pos hd, hi, hj, pow_zero, one_mul, one_mul]
    have hd : d ≠ 0 := fun e ↦ hj (congrFun e j)
    rw [if_neg hd, zero_pow hj, mul_zero, zero_mul, zero_smul]
  have hd : d ≠ 0 := fun e ↦ hi (congrFun e i)
  rw [if_neg hd, zero_pow hi, zero_mul, zero_mul, zero_smul]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

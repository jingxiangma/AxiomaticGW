/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerRetained
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerTrace

/-! # Cotangent differences for the elliptic star with two forgotten flags

The single-flag terms are equal by the identical weights. The four-point
rational component carrying both flags contributes at old powers zero and one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StarPower

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (h : Coefficient) (z : Coefficientˣ)

local notation "D" => (1 - h • ellipticBoundary N stable)
local notation "u" => (z : Coefficient)⁻¹

private theorem center_first (d : Fin 2 → ℕ) :
    starCenterPower U N P h z d = D * U.push 1 _ stable (intermediate U P z d) := by
  rw [starCenterPower, U.projection_formula, U.projection_formula]
  rfl

include L in
/-- On a center with two forgotten leaves, increasing an original power
gives two single-flag corrections and the simultaneous collision term. -/
theorem starCenterPower_step (d : Fin 2 → ℕ) (i : Fin 2) :
    starCenterPower U N P h z (d + Pi.single i 1) -
      starCenterPower U N P h z d * P.psi 1 _ stable i =
    if d i = 0 then (2 * u) • EllipticPairForget.retained U P D d z +
      (2 * u ^ 3) • (D * P.monomial 1 _ stable d)
    else if d i = 1 then u ^ 2 • (D * P.monomial 1 _ stable (Function.update d i 0))
    else 0 := by
  have bare : U.push 1 _ stable (intermediate U P z (d + Pi.single i 1)) -
      U.push 1 _ stable (intermediate U P z d) * P.psi 1 _ stable i =
      (if d i = 0 then u • remaining U P z d else 0) + hit U F P z i d := by
    rw [mul_comm _ (P.psi 1 _ stable i), ← U.projection_formula, ← map_sub,
      PsiBoundaryExpansion.forget_psi_eq F N P L.K L.hK, sub_mul,
      sub_sub_eq_add_sub, add_sub_right_comm, mul_comm (P.psi 1 _ stable.option (some i)),
      intermediate_step z L i d, map_add]
    split
    · rw [map_smul]; rfl
    · rw [map_zero]; rfl
  rw [center_first, center_first, mul_assoc D, ← mul_sub, bare]
  by_cases hi : d i = 0
  · rw [if_pos hi, if_pos hi, hit_of_zero z L i d hi, EllipticPairForget.retained,
      U.projection_formula]
    change D * (u • remaining U P z d + (u • remaining U P z d + _)) =
      (2 * u) • (D * remaining U P z d) + _
    rw [← add_assoc, ← add_smul, ← two_mul, mul_add, mul_smul_comm, mul_smul_comm]
  · rw [if_neg hi, if_neg hi, zero_add, hit_of_pos z L i d hi]
    split
    · rw [mul_smul_comm]
    · rw [mul_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

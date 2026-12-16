/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerStep

/-! # Cotangent differences when a leaf carries a marking

The old mark has a single contracted section. At the distal mark the
moving character removes the retained pole, with one two-pole correction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)
open StarPower

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (h : Coefficient) (z : Coefficientˣ)

local notation "D" => (1 - h • ellipticBoundary N stable)
local notation "u" => (z : Coefficient)⁻¹

variable (j : Fin 2) (d : Fin 2 → ℕ)

private theorem retained_first :
    starRetainedPower U N P h z j d = (z : Coefficient) ^ d j •
      (D * firstPush U P stable j (Function.update d j 0) z) := by
  rw [starRetainedPower, U.projection_formula]
  rfl

include L

/-- The section at i removes the forgotten pole and retains the other flag. -/
theorem starRetainedPower_step (i : Fin 2) (hij : i ≠ j) :
    starRetainedPower U N P h z j (d + Pi.single i 1) -
      starRetainedPower U N P h z j d * P.psi 1 _ stable i =
      if d i = 0 then ((z : Coefficient) ^ d j * u) • (D * flag P stable j z) else 0 := by
  have he : Function.update (d + Pi.single i 1) j 0 =
      Function.update d j 0 + Pi.single i 1 := by
    funext t
    by_cases ht : t = j
    · subst t
      rw [Function.update_self, Pi.add_apply, Function.update_self,
        Pi.single_eq_of_ne hij.symm, add_zero]
    rw [Function.update_of_ne ht, Pi.add_apply, Pi.add_apply, Function.update_of_ne ht]
  rw [retained_first, retained_first, he, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero,
    smul_mul_assoc, ← smul_sub, mul_assoc, ← mul_sub,
    first_step stable j _ z L i (EllipticPairForget.push_section U F L.Q i) hij,
    Function.update_of_ne hij]
  split
  · rename_i hi
    have hz : Function.update d j 0 = 0 := by
      funext t
      by_cases ht : t = j
      · subst t
        exact Function.update_self _ _ _
      have hi' : t = i := by omega
      rw [Function.update_of_ne ht, hi', hi, Pi.zero_apply]
    rw [hz, Pi.zero_def, P.monomial_zero, one_mul, mul_smul_comm, smul_smul]
  · rw [mul_zero, smul_zero]

/-- At j the moving cotangent cancels the retained flag. The second term
comes from the section where the two flag markings coincide. -/
theorem starRetainedPower_tip :
    starRetainedPower U N P h z j (d + Pi.single j 1) -
      starRetainedPower U N P h z j d * P.psi 1 _ stable j =
      (z : Coefficient) ^ d j •
        (EllipticPairForget.retained U P D (Function.update d j 0) z +
          u ^ 2 • (D * P.monomial 1 _ stable (Function.update d j 0))) := by
  have he : Function.update (d + Pi.single j 1) j 0 = Function.update d j 0 := by
    funext t
    by_cases ht : t = j
    · subst t
      rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne ht, Pi.add_apply, Pi.single_eq_of_ne ht, add_zero,
      Function.update_of_ne ht]
  rw [retained_first, retained_first, he, Pi.add_apply, Pi.single_eq_same, pow_succ,
    mul_smul, smul_mul_assoc, ← smul_sub, mul_assoc, ← mul_smul_comm, ← mul_sub,
    first_tip stable j _ z L (Function.update_self _ _ _)
      (EllipticPairForget.push_section U F L.Q j), mul_add, mul_smul_comm,
    EllipticPairForget.retained, U.projection_formula]
  rfl

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

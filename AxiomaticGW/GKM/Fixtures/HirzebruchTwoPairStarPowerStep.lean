/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerSection

/-! # The first forgetting map at an elliptic center

One smoothing flag survives. If an old mark meets the forgotten flag, the
surviving pole descends unchanged. If it is the surviving flag that meets
the forgotten flag, both poles contribute their constant terms.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag flag_inverse psi_pow_zero)
open PsiBoundaryExpansion

namespace StarPower

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} (P : PsiClasses C)
    {S : Type} [Fintype S] (s : StableArity 1 S) (j : S) (d : S → ℕ) (z : Coefficientˣ)

/-- Weighted class after forgetting one of two flags and retaining the other as j. -/
def firstPush : C.H 1 S :=
  U.push 1 _ s (P.monomial 1 _ s.option (starLift d) *
    (flag P s.option (some j) z * flag P s.option none z))

variable [DecidableEq S]

omit [Fintype S] in
/-- Raising an original exponent commutes with adding an auxiliary marking. -/
theorem lift_add (i : S) :
    starLift (d + Pi.single i 1) = starLift d + Pi.single (some i) 1 := by
  funext k
  cases k with
  | none => rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none i).symm, add_zero]; rfl
  | some l =>
    simp only [starLift, Option.elim_some, Pi.add_apply, Pi.single_apply, Option.some.injEq]

variable {U P} (L : Geometry U F N P) (i : S)
    (sec : U.push 1 _ s (tailPush F s i 1) = 1)

include L sec

/-- Contract the section retaining an arbitrary insertion on the main component. -/
theorem contract (x : C.H 1 S) : U.push 1 _ s (tailPush F s i x) = x := by
  have ht := forget_mul_tailPush F L.T s i x 1
  rw [mul_one] at ht
  rw [← ht, U.projection_formula, sec, mul_one]

private theorem colliding :
    U.push 1 _ s (tailPush F s i 1 * (P.monomial 1 _ s.option (starLift d) *
      (flag P s.option (some j) z * flag P s.option none z))) =
      if d i = 0 then (z : Coefficient)⁻¹ • (P.monomial 1 _ s d *
        (if j = i then (z : Coefficient)⁻¹ • 1 else flag P s j z)) else 0 := by
  rw [mul_comm (tailPush F s i 1), mul_assoc, mul_assoc _ _ (tailPush F s i 1),
    flag_section F P s i none (Or.inl rfl), mul_smul_comm, mul_smul_comm, map_smul]
  by_cases hji : j = i
  · subst j
    rw [if_pos rfl, flag_section F P s i _ (Or.inr rfl), mul_smul_comm,
      old_section, map_smul]
    split
    · rw [contract s L i sec, mul_smul_comm]
    · rw [map_zero, smul_zero, smul_zero]
  · rw [if_neg hji, flag_other F P s i j hji, mul_one, old_section]
    split
    · rw [contract s L i sec]
    · rw [map_zero, smul_zero]

/-- A genuine old mark has no correction once it already carries a positive power. -/
theorem first_step (hij : i ≠ j) :
    firstPush U P s j (d + Pi.single i 1) z - firstPush U P s j d z * P.psi 1 _ s i =
      if d i = 0 then (z : Coefficient)⁻¹ • (P.monomial 1 _ s d * flag P s j z)
      else 0 := by
  rw [firstPush, firstPush, lift_add, P.monomial_add, P.monomial_single, pow_one,
    mul_comm (P.monomial _ _ _ _), mul_assoc,
    mul_comm _ (P.psi 1 _ s i), ← U.projection_formula, ← map_sub, ← sub_mul,
    forget_psi_eq F N P L.K L.hK, sub_sub_cancel, colliding s j d z L i sec, if_neg hij.symm]

omit sec in
/-- When the surviving label is itself a smoothing pole, the moving weight
cancels that pole. The section gives an additional two constant factors. -/
theorem first_tip (hj : d j = 0) (sj : U.push 1 _ s (tailPush F s j 1) = 1) :
    (z : Coefficient) • firstPush U P s j d z - firstPush U P s j d z * P.psi 1 _ s j =
      U.push 1 _ s (P.monomial 1 _ s.option (starLift d) * flag P s.option none z) +
        (z : Coefficient)⁻¹ ^ 2 • P.monomial 1 _ s d := by
  rw [firstPush, mul_comm _ (P.psi 1 _ s j), ← U.projection_formula, ← map_smul,
    ← map_sub, Algebra.smul_def, ← sub_mul, forget_psi_eq F N P L.K L.hK,
    sub_sub_eq_add_sub, add_sub_right_comm, add_mul, map_add, colliding s j d z L j sj,
    if_pos hj, if_pos rfl, mul_smul_comm, mul_one, smul_smul, ← pow_two,
    mul_left_comm, ← mul_assoc (algebraMap _ _ _ - _), flag_inverse, one_mul]

end StarPower

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

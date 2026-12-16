/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerData
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPushforward

/-! # Marked powers on each term of an elliptic star

The first flag in the archive goes to the unmarked leaf whenever just
one leaf carries markings. For two distinct marked leaves the first
flag goes to the first marking. The equal poles allow a change of
product order only after summing the ordered source monomials.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag)
open EllipticPairHodge (attach flag_step)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)

/-- Slot 13. Both labels are on the center before either flag is forgotten. -/
def starCenterPowerTerm (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  U.push 1 _ stable (U.push 1 _ stable.option
    (P.monomial 1 _ stable.option.option (starLift (starLift d)) *
      doubleTerm N P stable.option.option (some none) none a))

/-- Slots 14 and 15. The first flag disappears, and the second replaces j. -/
def starRetainedPowerTerm (w : Coefficientˣ) (j : Fin 2) (d : Fin 2 → ℕ)
    (a : ActivePowers) : V :=
  (w : Coefficient) ^ d j • U.push 1 _ stable
    (P.monomial 1 _ stable.option (starLift (Function.update d j 0)) *
      doubleTerm N P stable.option none (some j) a)

/-- Slot 16. Both original labels are on the trivalent leaf. -/
def starTogetherPowerTerm (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  attach F P (d 0) (d 1) (C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)
    (U.push 1 _ stableArity (doubleTerm N P stableArity.option none (some 0) a)))

/-- Slot 17. Each labelled leaf contributes its own moving cotangent. -/
def starDistinctPowerTerm (w : Coefficientˣ) (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  ((w : Coefficient) ^ d 0 * (w : Coefficient) ^ d 1) • doubleTerm N P stable 0 1 a

/-- The two smoothing flags survive, replacing the two original labels. -/
def starDistinctPower (h : Coefficient) (z : Coefficientˣ) (d : Fin 2 → ℕ) : V :=
  ((z : Coefficient) ^ d 0 * (z : Coefficient) ^ d 1) • starDistinct N P h z

section
variable (h : Coefficient) (z : Coefficientˣ)

/-- The placement on two distinct leaves at power zero is the primary class. -/
theorem starDistinctPower_zero :
    starDistinctPower N P h z 0 = starDistinct N P h z := by
  rw [starDistinctPower, Pi.zero_apply, Pi.zero_apply, pow_zero, one_mul, one_smul]

/-- Subtracting the ancestor at one moving leaf cancels its pole and
leaves the other label as the unique smoothing flag. -/
theorem starDistinctPower_step (d : Fin 2 → ℕ) (i j : Fin 2) (hij : i ≠ j) :
    starDistinctPower N P h z (d + Pi.single i 1) -
      starDistinctPower N P h z d * P.psi 1 _ stable i =
      ((z : Coefficient) ^ d i * (z : Coefficient) ^ d j) • split N P h z j := by
  have order : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  have step := flag_step P (split N P h z j) (fun _ ↦ 0) z i
  have poles : split N P h z j * flag P stable i z = starDistinct N P h z := by
    rw [split, starDistinct, mul_assoc]
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mul_comm (flag _ _ _ _)]
    · rfl
  rw [P.monomial_zero, one_mul, mul_one, poles] at step
  have powers (e : Fin 2 → ℕ) :
      (z : Coefficient) ^ e 0 * (z : Coefficient) ^ e 1 =
      (z : Coefficient) ^ e i * (z : Coefficient) ^ e j := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  rw [starDistinctPower, starDistinctPower, powers, powers d, Pi.add_apply, Pi.single_eq_same,
    Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero, pow_succ, mul_right_comm,
    ← smul_smul, smul_mul_assoc, ← smul_sub, step]

/-- With both leaves marked no flag needs to be forgotten. -/
theorem starDistinctPower_series (d : Fin 2 → ℕ) :
    ((SourceFactors.double 0).powers.map fun a ↦
      (SourceFactors.double 0).scalar h z a • starDistinctPowerTerm N P z d a).sum =
      starDistinctPower N P h z d := by
  rw [starDistinctPower, starDistinct, ← double_series N P stable 0 1 0 (by decide),
    List.smul_sum]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, starDistinctPowerTerm, doubleTerm,
    smul_comm ((z : Coefficient) ^ d 0 * (z : Coefficient) ^ d 1)]

end

variable {U F N P} (L : Geometry U F N P) (h : Coefficient) (z : Coefficientˣ)
include L

/-- Sum the double series with both original powers on the elliptic center. -/
theorem starCenterPower_series (d : Fin 2 → ℕ) :
    ((SourceFactors.double 2).powers.map fun a ↦
      (SourceFactors.double 2).scalar h z a • starCenterPowerTerm U N P d a).sum =
      starCenterPower U N P h z d := by
  rw [starCenterPower]
  simp only [map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  rw [mul_left_comm, ← double_series N P stable.option.option (some none) none 2 (by decide),
    ← List.sum_map_mul_left]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, starCenterPowerTerm, doubleTerm, map_list_sum, map_smul,
    mul_smul_comm]

/-- The unmarked leaf precedes the marked leaf in canonical flag order. -/
theorem starRetainedPower_series (j : Fin 2) (d : Fin 2 → ℕ) :
    ((SourceFactors.double 1).powers.map fun a ↦
      (SourceFactors.double 1).scalar h z a • starRetainedPowerTerm U N P z j d a).sum =
      starRetainedPower U N P h z j d := by
  rw [starRetainedPower, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_comm (flag _ _ _ _), mul_left_comm,
    ← double_series N P stable.option none (some j) 1 (by decide),
    ← List.sum_map_mul_left, map_list_sum, List.smul_sum]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, starRetainedPowerTerm, doubleTerm, map_smul,
    mul_smul_comm, smul_comm ((z : Coefficient) ^ d j)]

/-- On a single marked leaf the old cotangents accompany the attachment. -/
theorem starTogetherPower_series (d : Fin 2 → ℕ) :
    ((SourceFactors.double 0).powers.map fun a ↦
      (SourceFactors.double 0).scalar h z a • starTogetherPowerTerm U F N P d a).sum =
      starTogetherPower U F N P h z d := by
  rw [starTogetherPower, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_comm (flag _ _ _ _), ← double_series N P stableArity.option none (some 0) 0 (by decide)]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, starTogetherPowerTerm, doubleTerm, map_list_sum, map_smul]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

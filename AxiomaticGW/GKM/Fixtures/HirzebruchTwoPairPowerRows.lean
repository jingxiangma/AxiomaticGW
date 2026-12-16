/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPowerSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerFan

/-! # Original cotangent powers on the ordered exceptional pair archive

Place the powers on the source curve of each monomial before pushing
forward. The archived list, including its lower degrees, stays unchanged.
A marked tip of the double cover has half the tangent weight, whereas the
far end of a simple chain has the opposite tangent weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "D" => Fin 2 → ℕ

/-- One ordered monomial on a marked support, before any scalar weighting.
The split index is the original label replaced by the smoothing flag. -/
def powerTerm (w : Coefficientˣ) (d : D) : Fin 20 → ActivePowers → V :=
  let z := pole w 0
  let far := -(w : Coefficient)
  let bothLabels := bothPowerTerm U N P d
  let apart := fun i v ↦ splitPowerTerm N P i v d
  let onTail := fun v u ↦ tailPowerTerm F N P v u d
  ![bothLabels, apart 1 z, apart 0 z, onTail 0 0,
    bothLabels, apart 1 0, apart 1 far, apart 0 0,
    fun a ↦ middlePowerTerm U F N P a.1 a.2 d, onTail 0 far,
    apart 0 far, onTail far 0, onTail 0 0,
    starCenterPowerTerm U N P d, starRetainedPowerTerm U N P w 1 d,
    starRetainedPowerTerm U N P w 0 d, starTogetherPowerTerm U F N P d,
    starDistinctPowerTerm N P w d, fun a ↦ cyclePowerTerm N P a.2 d, fun _ ↦ pointPower F N P d]

/-- Sum the original powers applied to every term at one support. -/
def powerRow (terms : Raw) (r : Bool) (i : Fin 20) (d : D) : V :=
  ((terms r i).map fun p ↦
    p.2.2 • powerTerm U F N P (wallWeight r) d i (activePowers r i p.1 p.2.1)).sum

/-- Apply the independent flat insertions and add both wall orientations. -/
def powerClass (terms : Raw) (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (x y : Fin 4 → Coefficient) (d : D) : V :=
  let part (r : Bool) := ∑ i, ((∑ j, ins r i 0 j * x j) * (∑ j, ins r i 1 j * y j)) •
    powerRow U F N P terms r i d
  part false + part true

private def series (s : SourceFactors) (H : Coefficient) (z : Coefficientˣ)
    (T : ActivePowers → V) : V :=
  (s.powers.map fun a ↦ s.scalar H z a • T a).sum

variable (h : Coefficient) (w : Coefficientˣ) (d : D)

private theorem sum_middle :
    series .middle h w (powerTerm U F N P w d 8) = middlePower U F N P h w d := by
  rw [← middlePower_series]
  simp only [series, SourceFactors.powers, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem sum_cycle :
    series .cycle h w (powerTerm U F N P w d 18) = cyclePower N P w d := by
  rw [← cyclePower_series]
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, one_mul]
  rfl

private theorem sum_point :
    series .point h w (powerTerm U F N P w d 19) = pointPower F N P d := by
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pow_zero, div_one, one_mul, one_smul, add_zero]
  rfl

variable {U F N P} (L : Geometry U F N P)
include L

private theorem sum_power (t : Coefficient) (i : Fin 20) :
    series (sourceFactors i) ((w+t) / ((w : Coefficient)*t)) (pole w i)
      (powerTerm U F N P w d i) = powerStable U F N P w t d i := by
  let H := (w+t) / ((w : Coefficient)*t)
  let z := pole w 0
  let far := -(w : Coefficient)
  fin_cases i
  · exact bothPower_series U N P H z d
  · exact splitPower_series N P H z 1 z d
  · exact splitPower_series N P H z 0 z d
  · exact tailPower_series F N P H z 0 0 d
  · exact bothPower_series U N P H w d
  · exact splitPower_series N P H w 1 0 d
  · exact splitPower_series N P H w 1 far d
  · exact splitPower_series N P H w 0 0 d
  · exact sum_middle U F N P H w d
  · exact tailPower_series F N P H w 0 far d
  · exact splitPower_series N P H w 0 far d
  · exact tailPower_series F N P H w far 0 d
  · exact tailPower_series F N P H w 0 0 d
  · exact starCenterPower_series L H w d
  · exact starRetainedPower_series L H w 1 d
  · exact starRetainedPower_series L H w 0 d
  · exact starTogetherPower_series L H w d
  · exact starDistinctPower_series N P H w d
  · exact sum_cycle U F N P H w d
  · exact sum_point U F N P H w d

/-- Summation at a single support yields its moving factor times the
closed geometric expression, at arbitrary original cotangent powers. -/
theorem powerRow_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 20) (d : D) :
    powerRow U F N P terms r i d = moving (wallWeight r) (transverse r) i •
      powerStable U F N P (wallWeight r) (transverse r) d i := by
  rw [powerRow, hr, expansion_sum, ← sum_power _ _ L]
  rfl

/-- The full termwise class agrees with the leading-coefficient reconstruction
after inserting the two original labelled powers. -/
theorem powerClass_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (x y : Fin 4 → Coefficient) (d : D) :
    powerClass U F N P terms ins x y d =
      powerFromRows U F N P (leading terms) ins x y d := by
  simp only [powerClass, powerFromRows, powerRow_eq L terms hr, leading_eq terms hr,
    smul_smul, mul_comm (moving _ _ _), mul_assoc]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

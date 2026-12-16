/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryDivisor
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTrace

/-! # Three degrees of ancestor moments on the exceptional wall

Opposite orientations cancel for the bare integral. Testing against one
cotangent instead retains a product of differences. In top degree both
ordered inputs contribute to the variation of the fixed-point trace.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairHodge (classValue)
open EllipticPairStabilization (stable)
open EllipticPairCalibration (orientations)
open PrimitiveCalibrationEdges (tangent tangent_gap)
open GenusOnePsi (stableArity)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "Π₀" => StateSpaceCertificate.Request.restrictions (request X)

private theorem directions : orientations X 0 = [(0, false), (0, true)] := by decide +kernel

private theorem weight : tangent X 0 = x-y := by
  rw [tangent_gap X 0 _ (by decide)]
  change (x-y) / ((1:ℕ) : Coefficient) = _
  rw [Nat.cast_one, div_one]

private theorem bare (A B : Fin 4 → Coefficient) :
    ((orientations X 0).map (EllipticPairQuadraticTrace.wall X 0 A B)).sum = 0 := by
  simp only [directions, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EllipticPairQuadraticTrace.wall, weight, Bool.false_eq_true, ↓reduceIte]
  change -(-1/(x-y)^3*(x-y)) * ((x-y)*y/(x-y)^3 - x/(x-y)^2) *
      ((A 1-A 3)*(B 1-B 3)) / 24 +
    -(-1/(x-y)^3*(x-y)) * (x*(y-x)/(-(x-y))^3 - y/(-(x-y))^2) *
      ((A 3-A 1)*(B 3-B 1)) / 24 = 0
  field_simp [x_sub_y_ne_zero]
  ring

private theorem linear (A B : Fin 4 → Coefficient) :
    ((orientations X 0).map (EllipticPairLinearTrace.wall X 0 A B)).sum =
      -2 * (A 3 - A 1) * (B 3 - B 1) / (x-y)^2 / 24 := by
  simp only [directions, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EllipticPairLinearTrace.wall, weight, Bool.false_eq_true, ↓reduceIte]
  change (-1/(x-y)^3*(x-y)) * ((x-y)*y/(x-y)^2 - x/(x-y)) *
      ((A 3-A 1)*B 1+(B 3-B 1)*A 1) / 24 +
    (-1/(x-y)^3*(x-y)) * (x*(y-x)/(-(x-y))^2 - y/(-(x-y))) *
      ((A 1-A 3)*B 3+(B 1-B 3)*A 3) / 24 = _
  field_simp [x_sub_y_ne_zero]
  ring

private theorem difference (j : Fin 4) :
    Π₀ 3 j - Π₀ 1 j = if j = 2 then x-y else 0 := by
  have h₁ : Π₀ 1 = ![1, 0, y, 0] := rfl
  have h₃ : Π₀ 3 = ![1, 0, x, 0] := rfl
  rw [h₁, h₃]
  fin_cases j <;> simp +decide [Matrix.cons_val_two]

private theorem variation (j l : Fin 4) :
    (∑ i : Fin 4, PrimitiveElliptic.moving X 0 ((request X).restrictions.col j) i *
      (request X).restrictions i l) =
      if j = 2 then (if l = 0 then 1 else if l = 2 then x + y else 0) else 0 := by
  simp only [Fin.sum_univ_four, exceptional_moving, Matrix.col_apply, difference,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    zero_mul, zero_add]
  have h₁ : Π₀ 1 = ![1, 0, y, 0] := rfl
  have h₃ : Π₀ 3 = ![1, 0, x, 0] := rfl
  rw [h₁, h₃]
  by_cases hj : j = 2
  · rw [if_pos hj, if_pos hj]
    fin_cases l <;> simp +decide [Matrix.cons_val_two] <;> field_simp [x_sub_y_ne_zero] <;> ring
  · simp only [if_neg hj, mul_zero, zero_mul, zero_add]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N P)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

include L

include hL in
/-- The two orientations cancel before specialization at total power zero. -/
theorem first_fan_bare (j l : Fin 4) :
    I.integrate 1 _ stable (classValue X U F P H 0 j l 0 0) = 0 := by
  rw [EllipticPairPrimaryIntegral.integral X U F N P H L hL, bare]

include hL in
/-- With one cotangent, only the exceptional pair survives. Both choices
of the retained labelled cotangent have the same sign and multiplicity. -/
theorem first_fan_linear (j l : Fin 4) (i : Fin 2) :
    I.integrate 1 _ stable (classValue X U F P H 0 j l 0 0 * P.psi 1 _ stable i) =
      if j = 2 ∧ l = 2 then -2/24 else 0 := by
  rw [EllipticPairPrimaryDivisor.integral X U F N P H L hL, linear]
  simp only [Matrix.col_apply, difference]
  by_cases hj : j = 2 <;> by_cases hl : l = 2 <;>
    simp only [hj, hl, true_and, false_and, if_true, if_false, zero_mul, mul_zero, zero_div]
  field_simp [x_sub_y_ne_zero]

/-- With two cotangents the ordered mixed unit-divisor pair is constant.
The exceptional pair still has a character-dependent coefficient. -/
theorem first_fan_top (j l : Fin 4) (r s : ℕ) (hrs : r + s = 2) :
    I.integrate 1 _ stable
      (classValue X U F P H 0 j l 0 0 * P.monomial 1 _ stable ![r, s]) =
      if j = 2 ∧ l = 2 then 2 * (x + y) / 24
      else if j = 0 ∧ l = 2 ∨ j = 2 ∧ l = 0 then 1 / 24 else 0 := by
  rw [EllipticPairPrimaryTop.integral X U F N P H L, variation, variation]
  · fin_cases j <;> fin_cases l <;> simp +decide [two_mul]
  · exact hrs

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

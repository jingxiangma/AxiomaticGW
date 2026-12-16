/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeCubic
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights

/-! # Summing the cubic tree coefficients at twice the exceptional curve

The four degree splits have a common wall denominator of order six. Only
the classical cubic numerator retains a transverse denominator. The two
orientations use the same raw vectors, so summation acts only on their
scalar coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubicTotal

open EquivariantCoefficients HirzebruchTwoWindow
open HirzebruchTwoMarkedSum (moment tree marking oriented_sum)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff)
open HirzebruchTwoMarkedTreeWeights (psi_eq kappa_eq)
open HirzebruchTwoMarkedTreeQuadratic (psiColumn kappaColumn)
open HirzebruchTwoMarkedTreeCubic
open HodgeBoundarySquareRows (half)
open GenusTwoClassicalCubicRows (triple)

variable (r : Bool) (a : Fin 4 → Coefficient) (d : Fin 49)

local notation "T" => HirzebruchTwoMarkedTreeWeights.total
local notation "w" => (wallWeight r : Coefficient)
local notation "t" => transverse r
local notation "u" => transverse (!r)
local notation "p" => (a 0 + t * a 2)
local notation "q" => (a 0 + u * a 2)

/-- Sum over the seven trees with the amplitude and marking of each locus. -/
def total : Coefficient := T r a (fun i ↦ weight r i d)

/-- Select a corolla in the raw cubic frame. -/
def η (j d : Fin 49) : Coefficient := if d = j then 1 else 0

/-- The constant flag moment multiplies both classical cubic generators. -/
def classical : Coefficient :=
  ((w - t) * q - (t + 4 * w) * p) * (-(u ^ 3) / (1728 * t) * (triple d : Coefficient) +
    (t ^ 3 + w ^ 3) / (360 * t) * (GenusTwoClassicalCubicRows.cubic d : Coefficient))

/-- One insertion into the quadratic classical class. -/
def linear : Coefficient :=
  u ^ 2 / 2 * (u * (p + 6 * q) * psiPush (fun j ↦ (half j : Coefficient)) d +
    ((2 * t - 7 * u) * p - 2 * t * q) * kappaPush (fun j ↦ (half j : Coefficient)) d)

/-- The four quadratic flags times the classical divisor. -/
def quadratic : Coefficient :=
  t * u / 24 * ((5 * (t + 3 * u) * p + 2 * t * q) * kappaTwoDivisor d -
    t * p * kappaPush kappaColumn d + 2 * t * q * psiPush kappaColumn d -
    (u * p + (8 * t + 14 * u) * q) * psiPush psiColumn d)

/-- The five pure cubic flags with no classical correction. -/
def flags : Coefficient :=
  t ^ 2 / 2 * (-((20 * t + 31 * u) * p + 2 * t * q) * η 0 d +
    2 * t * p * η 1 d - 2 * t * q * (η 3 d + η 5 d) +
    (u * p + (24 * t + 30 * u) * q) * η 6 d)

/-- Oriented tree sum before combining endpoints. -/
def oriented : Coefficient :=
  (classical r a d + linear r a d + quadratic r a d + flags r a d) / w ^ 6

theorem single_eq (j : Fin 49) (z : Coefficient) :
    (Pi.single j z : Fin 49 → Coefficient) d = z * η j d := by
  by_cases h : d = j
  · rw [h, Pi.single_eq_same, η, if_pos rfl, mul_one]
  · rw [Pi.single_eq_of_ne h, η, if_neg h, mul_zero]

private theorem flag_eq :
    T r a (fun i ↦ flagWeight r i d) = flags r a d / w ^ 6 := by
  simp only [HirzebruchTwoMarkedTreeWeights.total, tree, marking, flags,
    HirzebruchTwoMarkedBoundaryWeights.opposite]
  simp +decide [moving, leadingDenominator, atMark, Fin.sum_univ_succ, flagWeight, single_eq]
  field_simp [(wallWeight r).ne_zero]
  ring

private theorem second_eq :
    -(u / (w * t)) / 12 * T r a (fun i ↦ second r i d) = quadratic r a d / w ^ 6 := by
  simp only [HirzebruchTwoMarkedTreeWeights.total, tree, marking, quadratic,
    HirzebruchTwoMarkedBoundaryWeights.opposite]
  simp +decide [moving, leadingDenominator, atMark, Fin.sum_univ_succ, second,
    HirzebruchTwoMarkedTreeQuadratic.flagWeight]
  field_simp [(wallWeight r).ne_zero, transverse_ne r]
  ring

/-- Evaluate all seven terms for either orientation without enumerating
the raw column index. -/
theorem total_eq : total r a d = oriented r a d := by
  let b := -(u / (w * t)) / 12
  let h := fun j ↦ (half j : Coefficient)
  have hm : T r a (fun i ↦ moment r (i.castAdd 8)) =
      t ^ 2 / w ^ 3 * ((w - t) * q - (t + 4 * w) * p) := by
    have hs := oriented_sum r a
    have hz (i : Fin 8) : moment r (i.natAdd 7) = 0 := by fin_cases i <;> rfl
    rw [Fin.sum_univ_add (a := 7) (b := 8)] at hs
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hs
    exact hs
  have hs : total r a d =
      T r a (fun i ↦ moment r (i.castAdd 8)) * (b ^ 3 * (triple d : Coefficient) +
        (w⁻¹ ^ 3 + t⁻¹ ^ 3) / 360 * (GenusTwoClassicalCubicRows.cubic d : Coefficient)) +
      144 * b ^ 2 * (T r a (psiCoeff r) * psiPush h d +
        T r a (kappaCoeff r) * kappaPush h d) + b * T r a (fun i ↦ second r i d) +
      T r a (fun i ↦ flagWeight r i d) := by
    simp only [total, HirzebruchTwoMarkedTreeWeights.total, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weight]
    dsimp only [b, h]
    ring
  rw [hs, hm, psi_eq, kappa_eq, second_eq, flag_eq, oriented, add_div, add_div]
  congr 2
  dsimp only [b, h, classical, linear]
  field_simp [transverse_ne r, (wallWeight r).ne_zero]
  ring

/-- Symmetric power sums of the two transverse characters. -/
def power (n : ℕ) : Coefficient := x ^ n + y ^ n

local notation "v" => (x * y)

/-- Classical numerator over the two orientations. -/
def classicalSum : Coefficient :=
  ((3 * power 5 - v * power 3) * a 0 +
    (-power 6 + 6 * v * power 4 - 3 * v ^ 2 * power 2) * a 2) /
      (1728 * v) * (triple d : Coefficient) +
  ((-3 * power 5 + 10 * v * power 3 - 9 * v ^ 2 * power 1) * a 0 +
    (power 6 - 9 * v * power 4 + 33 * v ^ 2 * power 2 - 54 * v ^ 3) * a 2) /
      (360 * v) * (GenusTwoClassicalCubicRows.cubic d : Coefficient)

/-- Linear flag numerator over the two orientations. -/
def linearSum : Coefficient :=
  ((7 * power 3 * a 0 + (6 * power 4 + v * power 2) * a 2) *
      psiPush (fun j ↦ (half j : Coefficient)) d +
    (-7 * power 3 * a 0 + (4 * v ^ 2 - 9 * v * power 2) * a 2) *
      kappaPush (fun j ↦ (half j : Coefficient)) d) / 2

/-- Quadratic flag numerator over the two orientations. -/
def quadraticSum : Coefficient :=
  v / 24 * ((22 * power 1 * a 0 + (5 * power 2 + 34 * v) * a 2) * kappaTwoDivisor d -
    (power 1 * a 0 + power 2 * a 2) * kappaPush kappaColumn d +
    (2 * power 1 * a 0 + 4 * v * a 2) * psiPush kappaColumn d -
    (23 * power 1 * a 0 + (14 * power 2 + 18 * v) * a 2) * psiPush psiColumn d)

/-- Pure cubic flag numerator over the two orientations. -/
def flagSum : Coefficient :=
  (-((22 * power 3 + 31 * v * power 1) * a 0 + (20 * power 4 + 33 * v * power 2) * a 2) *
    η 0 d + 2 * (power 3 * a 0 + power 4 * a 2) * η 1 d -
    2 * (power 3 * a 0 + v * power 2 * a 2) * (η 3 d + η 5 d) +
    ((24 * power 3 + 31 * v * power 1) * a 0 + (25 * v * power 2 + 60 * v ^ 2) * a 2) *
    η 6 d) / 2

/-- The full tree contribution in a single raw column. -/
def combined : Coefficient :=
  (classicalSum a d + linearSum a d + quadraticSum a d + flagSum a d) / (x - y) ^ 6

private theorem classical_sum : classical true a d + classical false a d = classicalSum a d := by
  simp only [classical, classicalSum, power, wallWeight, Units.val_mk0,
    transverse, Bool.not_true, Bool.not_false]
  field_simp [x_ne_zero, y_ne_zero]
  ring

private theorem linear_sum : linear true a d + linear false a d = linearSum a d := by
  simp only [linear, linearSum, power, transverse, Bool.not_true, Bool.not_false]
  ring

private theorem quadratic_sum : quadratic true a d + quadratic false a d = quadraticSum a d := by
  simp only [quadratic, quadraticSum, power, transverse, Bool.not_true, Bool.not_false]
  ring

private theorem flag_sum : flags true a d + flags false a d = flagSum a d := by
  simp only [flags, flagSum, power, transverse, Bool.not_true, Bool.not_false]
  ring

/-- Summing the two endpoints keeps a common sixth wall power. -/
theorem sum_eq : (∑ r : Bool, total r a d) = combined a d := by
  simp only [Fintype.sum_bool, total_eq, oriented, combined, wallWeight, Units.val_mk0]
  rw [← neg_sub x y, Even.neg_pow (by decide : Even 6), ← add_div, ← classical_sum,
    ← linear_sum, ← quadratic_sum, ← flag_sum]
  congr 1
  abel

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubicTotal

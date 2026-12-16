/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadratic
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights

/-! # Summing the quadratic tree coefficients at twice the exceptional curve

The same three moments used at degree one multiply the quadratic projector
and the two divisor products. Four further terms come from the degree-two
flag layer. Keeping the column index free permits a single calculation for
all seventeen columns and both orientations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadraticTotal

open EquivariantCoefficients HirzebruchTwoWindow
open HirzebruchTwoMarkedSum (moment tree marking)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff)
open HirzebruchTwoMarkedTreeWeights (classical_eq psi_eq kappa_eq diagonal_near)
open HirzebruchTwoMarkedTreeQuadratic (weight flagWeight psiColumn kappaColumn)
open HodgeBoundarySquareRows (half)

variable (r : Bool) (a : Fin 4 → Coefficient) (d : Fin 17)

local notation "T" => HirzebruchTwoMarkedTreeWeights.total
local notation "w" => (wallWeight r : Coefficient)
local notation "t" => transverse r
local notation "u" => transverse (!r)
local notation "p" => (a 0 + t * a 2)
local notation "q" => (a 0 + u * a 2)

/-- Sum over the seven incidence constants with the old marking evaluated
at its actual endpoint. -/
def total : Coefficient := T r a (fun i ↦ weight r i d)

/-- Select a corolla column of the raw frame. -/
def η (j d : Fin 17) : Coefficient := if d = j then 1 else 0

/-- Contribution of the four corolla columns with the common factor
`t ^ 2 / (2 * w ^ 5)` removed. -/
def flags : Coefficient :=
  -(5 * (t + 3 * u) * p + 2 * t * q) * η 0 d +
    t * p * η 1 d - 2 * t * q * η 2 d + (u * p + (8 * t + 14 * u) * q) * η 3 d

/-- Single orientation with wall denominator of order five. -/
def oriented : Coefficient :=
  (24 * u ^ 2 * ((w - t) * q - (t + 4 * w) * p) * (half d : Coefficient) -
    t * u ^ 2 * (p + 6 * q) * psiColumn d +
    t * u * ((7 * u - 2 * t) * p + 2 * t * q) * kappaColumn d +
    12 * t ^ 2 * flags r a d) / (24 * w ^ 5)

/-- Both orientations with the common wall factor canceled. -/
def combined : Coefficient :=
  let s := x ^ 2 + y ^ 2
  let v := x * y
  let c := a 0
  let b := (x + y) * a 2
  (24 * ((s - 6*v)*b - (3*s + 2*v)*c) * (half d : Coefficient) -
    v * (7*c + 6*b) * psiColumn d + v * (7*c + 2*b) * kappaColumn d +
    12 * (((7*s + 22*v)*c + (5*s + 17*v)*b) * η 0 d -
      ((s + v)*c + s*b) * η 1 d + 2 * ((s + v)*c + v*b) * η 2 d -
      ((8*s + 23*v)*c + 9*v*b) * η 3 d)) / (24 * (x-y) ^ 4)

/-- Express a sparse column via its scalar indicator, leaving the index free. -/
theorem single_eq (j : Fin 17) (z : Coefficient) :
    (Pi.single j z : Fin 17 → Coefficient) d = z * η j d := by
  by_cases h : d = j
  · rw [h, Pi.single_eq_same, η, if_pos rfl, mul_one]
  · rw [Pi.single_eq_of_ne h, η, if_neg h, mul_zero]

private theorem flag_eq :
    T r a (fun i ↦ flagWeight r i d) = t ^ 2 / (2 * w ^ 5) * flags r a d := by
  simp only [HirzebruchTwoMarkedTreeWeights.total, tree, marking, flags,
    HirzebruchTwoMarkedBoundaryWeights.opposite]
  simp +decide [moving, leadingDenominator, atMark, Fin.sum_univ_succ, flagWeight, single_eq]
  field_simp [(wallWeight r).ne_zero]
  ring

/-- Evaluate the seven terms without splitting the column index. -/
theorem total_eq : total r a d = oriented r a d := by
  let b := -(u / (w * t)) / 12
  have h : total r a d =
      T r a (fun i ↦ moment r (i.castAdd 8)) *
        EllipticClassicalDiagonal.diagonal SurfaceTarget.hirzebruchOne
          (HirzebruchTwoMarkedDoubleCover.near r) * (144 * b * (half d : Coefficient)) +
      (T r a (psiCoeff r) * psiColumn d + T r a (kappaCoeff r) * kappaColumn d) * b +
      T r a (fun i ↦ flagWeight r i d) := by
    simp only [total, HirzebruchTwoMarkedTreeWeights.total, Finset.sum_mul,
      ← Finset.sum_add_distrib, diagonal_near]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [weight]
    dsimp only [b]
    ring
  rw [h, classical_eq, psi_eq, kappa_eq, flag_eq, oriented]
  dsimp only [b]
  field_simp [transverse_ne r, (wallWeight r).ne_zero]
  ring

/-- Summing the two orientations lowers the wall pole by one in every
column, including the four pure flag corrections. -/
theorem sum_eq : (∑ r : Bool, total r a d) = combined a d := by
  simp only [Fintype.sum_bool, total_eq, oriented, flags, combined, wallWeight, Units.val_mk0,
    transverse, Bool.not_true, Bool.not_false]
  rw [← neg_sub x y]
  field_simp [x_sub_y_ne_zero]
  ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadraticTotal

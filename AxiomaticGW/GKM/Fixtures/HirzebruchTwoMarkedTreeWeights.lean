/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeLinear
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryWeights

/-! # The three one-marked tree sums in codimension one

The classical projector contributes its linear part times the fundamental
flag moment. The two remaining columns come from the flags alone.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeWeights

open EquivariantCoefficients HirzebruchTwoWindow
open HirzebruchTwoMarkedSum (image moment tree marking oriented_sum)
open HirzebruchTwoMarkedTreeLinear (psiCoeff kappaCoeff)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedDoubleCover (near)
open EllipticClassicalDiagonal (diagonal)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "R" => SurfaceFrames.OneBlowup.request

variable (r : Bool) (a : Fin 4 → Coefficient)

local notation "w" => (wallWeight r : Coefficient)
local notation "t" => transverse r
local notation "u" => transverse (!r)
local notation "p" => (a 0 + t * a 2)
local notation "q" => (a 0 + u * a 2)

/-- The oriented scalar with any of the three flag factors. -/
def total (f : Fin 7 → Coefficient) : Coefficient :=
  ∑ i : Fin 7, graphConstant r (incidence r (i.castAdd 8)) *
    (∑ j, (R).restrictions (image r (i.castAdd 8)) j * a j) * f i

theorem diagonal_near : diagonal X (near r) = -(u / (w * t)) / 12 := by
  have e : (EquivariantCalibrationReplay.request X).euler (near r) = w * t := by
    rw [← pointEuler_near, pointEuler, dif_pos (by cases r <;> decide),
      SurfaceReplay.OneBlowup.accepted.euler_eq]
    cases r <;> rfl
  have s : (EquivariantCalibrationReplay.request X).tangentSum (near r) = u := by
    cases r <;> rfl
  rw [diagonal, e, s]

/-- Coefficient of the classical ψ, κ and node combination. -/
theorem classical_eq :
    total r a (fun i ↦ moment r (i.castAdd 8)) * diagonal X (near r) =
      -(u * t) / (12 * w ^ 4) * ((w - t) * q - (t + 4 * w) * p) := by
  have hs := oriented_sum r a
  have zero (i : Fin 8) : moment r (i.natAdd 7) = 0 := by fin_cases i <;> rfl
  rw [Fin.sum_univ_add (a := 7) (b := 8)] at hs
  simp only [zero, mul_zero, Finset.sum_const_zero, add_zero] at hs
  rw [total, hs, diagonal_near]
  field_simp [transverse_ne r, Units.ne_zero (wallWeight r)]

/-- External cotangent contribution of the smoothing series. -/
theorem psi_eq : total r a (psiCoeff r) = t ^ 2 * u / (2 * w ^ 4) * (p + 6 * q) := by
  simp only [total, tree, marking, HirzebruchTwoMarkedBoundaryWeights.opposite]
  simp +decide [moving, leadingDenominator, atMark, Fin.sum_univ_succ, psiCoeff]
  field_simp [Units.ne_zero (wallWeight r)]
  ring

/-- First κ contribution, with the two coincident section terms. -/
theorem kappa_eq : total r a (kappaCoeff r) =
    t ^ 2 / (2 * w ^ 4) * ((2 * t - 7 * u) * p - 2 * t * q) := by
  simp only [total, tree, marking, HirzebruchTwoMarkedBoundaryWeights.opposite]
  simp +decide [moving, leadingDenominator, atMark, Fin.sum_univ_succ, kappaCoeff]
  field_simp [Units.ne_zero (wallWeight r)]
  ring

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeWeights

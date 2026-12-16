/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalLower
public import AxiomaticGW.GKM.GiventalGenusTwoDivisors

/-! # The Hodge expression through codimension two in unmarked genus two

The order-two graph combination is 72 times the square of the first
Hodge class. The raw row relations, identification of that square and
Mumford's divisor equation remain explicit geometric inputs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

open EquivariantCoefficients EquivariantCalibrationReplay GiventalGraphAction
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticClassicalDiagonal (diagonal)
open GiventalGenusTwoBoundary (Relations Picard unit kappa irr sep column_eq kappaTwo kappaSquare)
open AdmcyclesGenusTwo (columns)
open StrataModule (basis)

variable (X : SurfaceTarget) (a : Fin 0 → Index X → Coefficient)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 0))

local notation "J" => factors (certifiedJet X 3)

attribute [local instance] strataRealizationModule

/-- The eight raw columns reduce to 72 times the supplied Hodge square
by the checked unmarked genus-two relations. -/
theorem quadraticClass_eq (hz : Relations Z) (first : C.H 2 (Fin 0))
    (hsq : first ^ 2 = (1 / 480 : Coefficient) • Z.map (basis (columns 7)) +
      (1 / 5 : Coefficient) • Z.map (basis (columns 3))) :
    quadraticClass Z = (72 : Coefficient) • first ^ 2 := by
  rw [quadraticClass, hsq]
  simp only [column_eq Z hz 2, column_eq Z hz 3, column_eq Z hz 4,
    column_eq Z hz 5, column_eq Z hz 6, column_eq Z hz 7]
  have smul (r : ℚ) (y : C.H 2 (Fin 0)) : algebraMap ℚ Coefficient r • y = r • y := rfl
  have map (r : ℚ) : (1 : Coefficient) / algebraMap ℚ Coefficient r =
      algebraMap ℚ Coefficient (1 / r) := by rw [map_div₀, map_one]
  rw [← map_ofNat (algebraMap ℚ Coefficient) 2, ← map_ofNat (algebraMap ℚ Coefficient) 8,
    ← map_ofNat (algebraMap ℚ Coefficient) 72, ← map_ofNat (algebraMap ℚ Coefficient) 480,
    ← map_ofNat (algebraMap ℚ Coefficient) 5]
  simp only [map, smul, kappaTwo, kappaSquare, Matrix.cons_val]
  module

/-- The classical graph action on the entire unmarked frame through
codimension two, before any integration. -/
theorem through_two (hz : Relations Z) (hfund : Z.map (basis unit) = 1)
    (pic : Picard Z) (first : C.H 2 (Fin 0)) (hfirst : pic.hodge = first)
    (hsq : first ^ 2 = (1 / 480 : Coefficient) • Z.map (basis (columns 7)) +
      (1 / 5 : Coefficient) • Z.map (basis (columns 3))) :
    ∑ x ∈ TautologicalStratum.boundedStrata (Fin 0) 2 2,
      (J).stratumCoefficient x a • Z.map (basis x) =
    ∑ i, (request X).euler i •
      (1 + (12 * diagonal X i) • first + (72 * diagonal X i ^ 2) • first ^ 2) := by
  have hl := lower X a Z
  conv_lhs at hl =>
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      GiventalGenusTwoBoundary.lower, Matrix.cons_val_zero, Matrix.cons_val_succ,
      ← add_assoc]
  have hdiv := pic.mumford
  rw [hfirst, map_ofNat, map_div₀, map_one, map_ofNat] at hdiv
  rw [GiventalGenusTwoBoundary.sum_frame, hl, hfund, ← hdiv, quadratic X a Z,
    quadraticClass_eq Z hz first hsq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_add _ (1 + _), smul_smul, mul_comm (diagonal X i) 12, smul_smul,
    smul_smul, mul_assoc, mul_comm (_ ^ 2) 72]

end AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

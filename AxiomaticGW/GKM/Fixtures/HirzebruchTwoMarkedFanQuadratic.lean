/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryQuadraticTotal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedQuadraticWeights

/-! # The degree-two fixed-locus sum at twice the exceptional curve

Each wall orientation contributes seven trees and eight nodal terms.
Their common seventeen-column frame keeps all gluing and automorphism
factors in the coefficients before integration on the marked genus-two space.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedFanQuadratic

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (graphConstant)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedLoci (stabilized fromRows)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedComparison (fan)
open HodgeBoundarySquareRows (columns)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "V" => Fin 4 → Coefficient
local notation "R" => SurfaceFrames.OneBlowup.request.restrictions

variable (a : V)

/-- Closed sum of the tree and boundary coefficients in the raw frame. -/
def weights (d : Fin 17) : Coefficient :=
  HirzebruchTwoMarkedTreeQuadraticTotal.combined a d +
    HirzebruchTwoMarkedBoundaryQuadraticTotal.combined a d

set_option maxHeartbeats 900000 in
-- The seventeen coordinates include the rational casts of the classical graph.
/-- Symmetric numerator table after combining the two wall orientations.
The common wall denominator is retained for all columns at once. -/
theorem weights_eq (d : Fin 17) :
    weights a d = HirzebruchTwoMarkedQuadraticWeights.weights a d := by
  simp only [weights, HirzebruchTwoMarkedTreeQuadraticTotal.combined,
    HirzebruchTwoMarkedBoundaryQuadraticTotal.combined, HirzebruchTwoMarkedQuadraticWeights.weights,
    div_mul_eq_div_div, ← add_div]
  congr 1
  fin_cases d <;>
    simp +decide only [HirzebruchTwoMarkedTreeQuadraticTotal.η, HodgeBoundarySquareRows.half,
      HirzebruchTwoMarkedTreeQuadratic.psiColumn, HirzebruchTwoMarkedTreeQuadratic.kappaColumn,
      Pi.single_apply, Pi.add_apply, Fin.isValue, ↓reduceIte,
      mul_zero, mul_one, sub_zero, add_zero, zero_add] <;>
    norm_num <;> ring

variable {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient V (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "U" => G.elliptic.forget
local notation "S" => G.elliptic.sep
local notation "N" => G.elliptic.irr
local notation "Z" => A 2 (Fin 1)

include hd L hA

private theorem oriented (r : Bool) :
    (∑ i : Fin 15, (graphConstant r (incidence r i) * ∑ j, R (image r i) j * a j) •
      part 2 (stabilized U P S N F r i)) =
      ∑ d, (HirzebruchTwoMarkedTreeQuadraticTotal.total r a d +
        HirzebruchTwoMarkedBoundaryQuadraticTotal.total r a d) •
        (Z).map (basis (columns d)) := by
  have hb (i : Fin 8) :
      part 2 (HirzebruchTwoMarkedBoundary.stabilized U P S N F r i) =
        ∑ d, HirzebruchTwoMarkedBoundaryQuadraticTotal.coeff r i d •
          (Z).map (basis (columns d)) :=
    (HirzebruchTwoMarkedBoundaryHigher.projection G hd r i 1).trans
      (HirzebruchTwoMarkedBoundaryQuadraticTotal.quadratic L G.elliptic.curves r i)
  rw [Fin.sum_univ_add (a := 7) (b := 8)]
  simp only [stabilized, Fin.addCases_left, Fin.addCases_right,
    HirzebruchTwoMarkedTreeQuadratic.quadratic G L hA, hb, Finset.smul_sum,
    smul_smul, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, HirzebruchTwoMarkedTreeQuadraticTotal.total,
      HirzebruchTwoMarkedTreeWeights.total]
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, HirzebruchTwoMarkedBoundaryQuadraticTotal.total]

/-- The degree-two class of all thirty stabilized terms at an arbitrary flat insertion. -/
theorem quadratic :
    part 2 (fan G a) = ∑ d : Fin 17,
      HirzebruchTwoMarkedQuadraticWeights.weights a d • (Z).map (basis (columns d)) := by
  simp only [fan, fromRows, map_sum, map_smul, oriented a G hd L hA]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Finset.sum_add_distrib,
    HirzebruchTwoMarkedTreeQuadraticTotal.sum_eq, HirzebruchTwoMarkedBoundaryQuadraticTotal.sum_eq,
    ← weights_eq, weights]

end AxiomaticGW.GKM.HirzebruchTwoMarkedFanQuadratic

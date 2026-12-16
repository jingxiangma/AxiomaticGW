/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeCubicComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubic

/-! # Cubic fixed-locus class at twice the exceptional curve

The two quadratic elliptic corrections are in the span of the existing
realized relations. Restore both before comparing the forty-nine ordered
coefficients of the one-marked genus-two class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedFanCubic

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (graphConstant)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedLoci (stabilized fromRows)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedComparison (fan)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "V" => Fin 4 → Coefficient
local notation "R" => SurfaceFrames.OneBlowup.request.restrictions

variable (a : V)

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
      part 3 (stabilized U P S N F r i)) =
      ∑ d, (HirzebruchTwoMarkedTreeCubicTotal.total r a d +
        HirzebruchTwoMarkedBoundaryCubicTotal.total r a d) •
        (Z).map (basis (columns d)) := by
  have boundary (i : Fin 8) :
      HirzebruchTwoMarkedBoundaryHigher.layers P U S N r 2 i =
        ∑ d, HirzebruchTwoMarkedBoundaryCubicTotal.coeff r i d •
          (Z).map (basis (columns d)) := by
    refine Fin.addCases (m := 6) (n := 2) (fun k ↦ ?_) (fun k ↦ ?_) i
    · simp only [HirzebruchTwoMarkedBoundaryCubicTotal.coeff, Fin.addCases_left]
      rw [HirzebruchTwoMarkedSepCubicWeights.cubic L G.elliptic.curves,
        HirzebruchTwoMarkedSepCubicCorrection.sum_eq G hA]
    · simp only [HirzebruchTwoMarkedBoundaryCubicTotal.coeff, Fin.addCases_right]
      exact HirzebruchTwoMarkedLoopCubicCorrection.cubic G L hA r k
  have hb (i : Fin 8) :
      part 3 (HirzebruchTwoMarkedBoundary.stabilized U P S N F r i) =
        ∑ d, HirzebruchTwoMarkedBoundaryCubicTotal.coeff r i d •
          (Z).map (basis (columns d)) :=
    (HirzebruchTwoMarkedBoundaryHigher.projection G hd r i 2).trans (boundary i)
  rw [Fin.sum_univ_add (a := 7) (b := 8)]
  simp only [stabilized, Fin.addCases_left, Fin.addCases_right,
    HirzebruchTwoMarkedTreeCubic.cubic G L hA, hb, Finset.smul_sum,
    smul_smul, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, HirzebruchTwoMarkedTreeCubicTotal.total,
      HirzebruchTwoMarkedTreeWeights.total]
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, HirzebruchTwoMarkedBoundaryCubicTotal.total]

/-- The degree-three class of all thirty stabilized terms at an arbitrary flat insertion. -/
theorem cubic :
    part 3 (fan G a) = ∑ d : Fin 49,
      HirzebruchTwoMarkedCubicWeights.weights a d • (Z).map (basis (columns d)) := by
  simp only [fan, fromRows, map_sum, map_smul, oriented a G hd L hA]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Finset.sum_add_distrib,
    HirzebruchTwoMarkedTreeCubicTotal.sum_eq, HirzebruchTwoMarkedBoundaryCubicTotal.sum_eq,
    HirzebruchTwoMarkedTreeCubicComparison.weights_eq]

end AxiomaticGW.GKM.HirzebruchTwoMarkedFanCubic

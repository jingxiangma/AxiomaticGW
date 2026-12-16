/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalProfile
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
public import AxiomaticGW.GKM.GiventalDiagonalGraph

/-! # The classical genus-two graph coefficient without external insertions

Every nonconstant coloring crosses an off-diagonal edge. Thus one
fixed-point index determines the whole connected contribution, including
the loop flags. The original decorated graph still determines the symmetry
factor. No quotient or gluing normalization is changed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

open EquivariantCoefficients
open EquivariantCalibrationReplay GiventalGraphAction
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog)
open UnmarkedGenusTwoFactors (vertex_eq edge_eq)

variable (X : SurfaceTarget) (a : Fin 0 → Index X → Coefficient)
    (G : DecoratedStableGraph (Fin 0)) (hg : G.graph.totalGenus = 2) (hd : G.codimension ≤ 3)

local notation "J" => factors (certifiedJet X 3)

include hd

/-- Diagonal specialization of the actual jet sum, with no leg factors. -/
theorem coefficient :
    (J).stratumCoefficient (TautologicalStratum.mk G hg) a =
      ∑ i, ((∏ v, (J).vertex i (G.graph.genus v) (G.kappaPower v)) *
        ∏ j, (J).edge (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1) i i) /
          (G.automorphismCount : Coefficient) := by
  change (if G.codimension ≤ 3 then (J).coefficient G a else 0) = _
  rw [if_pos hd, Factors.coefficient_of_diagonal _ _ _ hd, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Factors.colored, show (Finset.univ : Finset (Fin 0)) = ∅ from Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
  · intro p q hpq i j hij
    rw [edge_eq X p q (by omega), if_neg hij]

/-- The finite profile evaluates the connected graph coefficient through
codimension three for every surface, including repeated loops and branches. -/
theorem coefficient_eq :
    (J).stratumCoefficient (TautologicalStratum.mk G hg) a =
      ∑ i, weight ((request X).euler i) (diagonal X i) (cubicLog X i) (profile G) := by
  rw [coefficient X a G hg hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv (v) := vertex_eq X i (G.graph.genus v) (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have he (j) := edge_eq X (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
    (by have := ((jet_bounds G).2.2 j).trans hd; omega) i i
  simp only [hv, he, if_true, weight, profile, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]

end AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

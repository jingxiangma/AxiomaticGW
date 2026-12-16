/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFactors
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopProfiles
public import AxiomaticGW.GKM.GiventalDiagonalGraph

/-! # The full top part of the two-marked Bernoulli graph

At genus one the Euler factors cancel for every colour. The entire
degree-two graph is a fixed trace multiplied by the same vector of
nineteen rational coefficients on each target.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopWeights

open EquivariantCoefficients EquivariantCalibrationReplay GiventalGraphAction
open EllipticPairTopFactors EllipticPairTopProfiles EllipticPairTopFrame
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open ClassicalBernoulliLoop (certifiedJet)

variable (X : SurfaceTarget) (a : Fin 2 → Index X → Coefficient)

/-- The two ordered fixed-point insertions with the quadratic Bernoulli weight. -/
def trace : Coefficient := ∑ i, (diagonal X i) ^ 2 * (a 0 i * a 1 i)

private theorem fixed (G : DecoratedStableGraph (Fin 2)) (hd : G.codimension ≤ 2)
    (i : Index X) :
    algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹ *
      (factors (certifiedJet X 2)).colored G (fun _ ↦ i) a =
    weight ((request X).euler i) (diagonal X i) (profile G) * (a 0 i * a 1 i) := by
  have hκ (v) := vertex_eq X i (G.graph.genus v) (G.kappaPower v)
    (((jet_bounds G).1 v).trans hd)
  have hl (s) := leg_eq X (G.legPsiPower s) (((jet_bounds G).2.1 s).trans hd) i (a s)
  have he (j) := edge_eq X (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
    (by have := ((jet_bounds G).2.2 j).trans hd; omega) i i
  simp only [Factors.colored, hκ, hl, he, weight, profile, List.map_ofFn,
    List.prod_ofFn, Function.comp_apply, Fin.prod_univ_two, map_inv₀, map_natCast]
  ac_rfl

/-- The finite colour sum for an actual top stratum, including its graph automorphisms. -/
theorem coefficient (j : Fin 19) :
    (factors (certifiedJet X 2)).stratumCoefficient (columns j) a =
      multiplier j * trace X a := by
  have hd : (representative j).codimension ≤ 2 := by
    have h := columns_codimension j
    rw [← columns_eq, TautologicalStratum.codimension_mk] at h
    exact h.le
  rw [← columns_eq j]
  change (if (representative j).codimension ≤ 2 then
    (factors (certifiedJet X 2)).coefficient (representative j) a else 0) = _
  rw [if_pos hd, Factors.coefficient_of_diagonal _ _ _ hd, Finset.mul_sum, trace, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [fixed X a _ hd, weight_eq _ _ ((certifiedJet X 2).euler_ne i), mul_assoc]
  · intro p q h i k hik
    rw [edge_eq X p q (by omega), if_neg hik]

end AxiomaticGW.GKM.EllipticPairTopWeights

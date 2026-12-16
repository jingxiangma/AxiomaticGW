/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicOneMark
import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
import AxiomaticGW.GKM.GiventalDiagonalGraph

/-! # Classical graph weight with one projector marking

The diagonal edges force a constant coloring, which the marked state fixes.
The decorated automorphism order therefore converts the single raw weight
directly into the coefficient of the stratum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicProjectorWeight

open EquivariantCoefficients
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicOneMark (base)
open GiventalGraphAction (Factors jet_bounds)

variable (X : SurfaceTarget) (G : DecoratedStableGraph (Fin 1)) (i : Index X)
    (hd : G.codimension ≤ 3)

local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)

include hd

/-- Only the chosen projector contributes to the classical coloring sum. -/
theorem coefficient :
    (B).coefficient G (fun _ ↦ Pi.single i 1) =
      algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹ * base X G i := by
  have h (p q : ℕ) (hp : p + q + 1 ≤ 3) (j k : Index X) (hne : j ≠ k) :
      (B).edge p q j k = 0 := by
    rw [UnmarkedGenusTwoFactors.edge_eq X p q (by omega), if_neg hne]
  rw [Factors.coefficient_of_diagonal _ h _ hd, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rfl
  intro j _ hji
  rw [Factors.colored, Fin.prod_univ_one,
    PrimitiveCubicClassicalLeg.leg_eq X _ (((jet_bounds G).2.1 0).trans hd),
    Pi.single_eq_of_ne hji, mul_zero, mul_zero, zero_mul]

/-- Isomorphic decorated graphs have the same raw projector weight,
including when the isomorphism interchanges the two flags of an edge. -/
theorem base_iso {H : DecoratedStableGraph (Fin 1)} (φ : G.Iso H) :
    base X G i = base X H i := by
  have h := (B).coefficient_iso φ hd (fun _ ↦ Pi.single i 1)
  rw [coefficient X G i hd, coefficient X H i (φ.codimension_eq ▸ hd),
    φ.automorphismCount_eq] at h
  have hn : (H.automorphismCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'
  exact mul_left_cancel₀ ((map_ne_zero (algebraMap ℚ Coefficient)).mpr (inv_ne_zero hn)) h

end AxiomaticGW.GKM.PrimitiveCubicProjectorWeight

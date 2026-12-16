/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoColumns
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalProfile

/-! # Cubic contraction of the unmarked Bernoulli graph sum

The integrated weights are computed with the actual decorated symmetry
orders. The integers multiplying them are raw volumes in units of 1/5760.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open EquivariantCoefficients UnmarkedGenusTwoDiagonal
open GenusTwoClassicalCubic (vertex flag)

/-- The first seventeen columns are in the order of the monomial frame.
The final seven formal columns have a dimensionally impossible decoration. -/
def mass : Fin 24 → ℕ :=
  ![5, 24, 86, 10, 10, 10, 240, 720, 480, 240, 240, 240, 240,
    5760, 5760, 5760, 5760, 0, 0, 0, 0, 0, 0, 0]

/-- Genus and kappa exponents, edge decorations, and symmetry divisor. -/
def profiles : Fin 24 → Profile :=
  ![⟨[(2, 0, 0, 1)], [], 1⟩,
    ⟨[(2, 1, 1, 0)], [], 1⟩,
    ⟨[(2, 3, 0, 0)], [], 1⟩,
    ⟨[(1, 1, 0, 0), (1, 1, 0, 0)], [(0, 0)], 2⟩,
    ⟨[(1, 1, 0, 0), (1, 0, 0, 0)], [(0, 1)], 1⟩,
    ⟨[(1, 0, 0, 0), (1, 0, 0, 0)], [(1, 1)], 2⟩,
    ⟨[(1, 0, 1, 0)], [(0, 0)], 2⟩,
    ⟨[(1, 2, 0, 0)], [(0, 0)], 2⟩,
    ⟨[(1, 1, 0, 0)], [(1, 0)], 1⟩,
    ⟨[(1, 0, 0, 0)], [(2, 0)], 1⟩,
    ⟨[(1, 0, 0, 0)], [(1, 1)], 2⟩,
    ⟨[(1, 1, 0, 0), (0, 0, 0, 0)], [(0, 0), (0, 0)], 2⟩,
    ⟨[(1, 0, 0, 0), (0, 0, 0, 0)], [(1, 0), (0, 0)], 2⟩,
    ⟨[(0, 1, 0, 0)], [(0, 0), (0, 0)], 8⟩,
    ⟨[(0, 0, 0, 0)], [(0, 0), (1, 0)], 2⟩,
    ⟨[(0, 0, 0, 0), (0, 0, 0, 0)], [(0, 0), (0, 0), (0, 0)], 8⟩,
    ⟨[(0, 0, 0, 0), (0, 0, 0, 0)], [(0, 0), (0, 0), (0, 0)], 12⟩,
    ⟨[(1, 0, 1, 0), (1, 0, 0, 0)], [(0, 0)], 1⟩,
    ⟨[(1, 2, 0, 0), (1, 0, 0, 0)], [(0, 0)], 1⟩,
    ⟨[(1, 1, 0, 0), (1, 0, 0, 0)], [(1, 0)], 1⟩,
    ⟨[(1, 0, 0, 0), (1, 0, 0, 0)], [(2, 0)], 1⟩,
    ⟨[(1, 0, 0, 0), (0, 1, 0, 0)], [(0, 0), (0, 0)], 2⟩,
    ⟨[(1, 0, 0, 0), (0, 0, 0, 0)], [(0, 1), (0, 0)], 2⟩,
    ⟨[(1, 0, 0, 0), (0, 0, 0, 0)], [(0, 0), (1, 0)], 1⟩]

theorem profiles_checked : ∀ i, profile (representative i) = profiles i := by
  decide +kernel

set_option maxHeartbeats 1600000 in
-- Expand the 24 checked profiles before clearing the nonzero Euler denominator.
theorem weighted_sum (e b c : Coefficient) (he : e ≠ 0) :
    (∑ j, weight e b c (profile (representative j)) * (mass j : Coefficient)) =
      e * (576 * b ^ 3 + 120 * c) := by
  simp only [profiles_checked]
  norm_num [Fin.sum_univ_succ, profiles, mass, weight, vertex, flag, he]
  field_simp
  ring

end AxiomaticGW.GKM.UnmarkedGenusTwo

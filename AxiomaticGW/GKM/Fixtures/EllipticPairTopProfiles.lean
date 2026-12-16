/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame

/-! # Fixed-point weights on the nineteen two-marked elliptic strata

For one colour, a connected graph of genus one has as many genus-zero
vertex factors of the inverse Euler class as edge factors of the Euler
class. The two cotangent legs are kept in their original order. Symmetries
are those of the decorated graph, including any flag decorations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopProfiles

open EquivariantCoefficients EllipticPairTopFrame
open GenusTwoClassicalQuadratic (leg flag translation)

/-- The data used by a constant colouring after extracting both insertions. -/
structure Profile where
  /-- Genus and exponents of the first two kappa classes at each vertex. -/
  vertices : List (ℕ × ℕ × ℕ)
  /-- Cotangent powers at the ordered markings. -/
  legs : ℕ × ℕ
  /-- Cotangent powers at both flags of each edge. -/
  flags : List (ℕ × ℕ)
  /-- Size of the stabilizer of all the decorations and labels. -/
  symmetry : ℕ
deriving DecidableEq

/-- Read the exponents and symmetry directly from the graph. -/
def profile (G : DecoratedStableGraph (Fin 2)) : Profile :=
  ⟨List.ofFn (fun v ↦ (G.graph.genus v, G.kappaPower v 1, G.kappaPower v 2)),
    (G.legPsiPower 0, G.legPsiPower 1),
    List.ofFn (fun j ↦ (G.halfEdgePsiPower j 0, G.halfEdgePsiPower j 1)),
    G.automorphismCount⟩

/-- Complete fixed-colour product after factoring out the two marked states. -/
def weight (e b : Coefficient) (p : Profile) : Coefficient :=
  (p.symmetry : Coefficient)⁻¹ *
    (p.vertices.map (fun v ↦ e⁻¹ * e ^ v.1 * translation b v.2)).prod *
    (leg b p.legs.1 * leg b p.legs.2) * (p.flags.map (flag e b)).prod

private def profiles : Fin 19 → Profile :=
  ![⟨[(1, 0, 1)], (0, 0), [], 1⟩,
    ⟨[(1, 2, 0)], (0, 0), [], 1⟩,
    ⟨[(1, 1, 0)], (1, 0), [], 1⟩,
    ⟨[(1, 1, 0)], (0, 1), [], 1⟩,
    ⟨[(1, 0, 0)], (2, 0), [], 1⟩,
    ⟨[(1, 0, 0)], (0, 2), [], 1⟩,
    ⟨[(1, 0, 0)], (1, 1), [], 1⟩,
    ⟨[(0, 1, 0)], (0, 0), [(0, 0)], 2⟩,
    ⟨[(0, 0, 0)], (1, 0), [(0, 0)], 2⟩,
    ⟨[(0, 0, 0)], (0, 1), [(0, 0)], 2⟩,
    ⟨[(0, 0, 0)], (0, 0), [(1, 0)], 1⟩,
    ⟨[(1, 1, 0), (0, 0, 0)], (0, 0), [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (0, 0, 0)], (0, 0), [(1, 0)], 1⟩,
    ⟨[(1, 0, 0), (0, 1, 0)], (0, 0), [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (0, 0, 0)], (0, 0), [(0, 1)], 1⟩,
    ⟨[(1, 0, 0), (0, 0, 0)], (1, 0), [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (0, 0, 0)], (0, 1), [(0, 0)], 1⟩,
    ⟨[(0, 0, 0), (0, 0, 0)], (0, 0), [(0, 0), (0, 0)], 2⟩,
    ⟨[(0, 0, 0), (0, 0, 0)], (0, 0), [(0, 0), (0, 0)], 2⟩]

set_option maxRecDepth 12000 in
-- Reduce all labelled incidences, exponents and automorphism counts in the kernel.
private theorem profiles_checked (j : Fin 19) : profile (representative j) = profiles j := by
  fin_cases j <;> decide +kernel

/-- Multipliers of the square of the first Bernoulli coefficient.
In particular a decorated loop flag destroys the factor of two in the stabilizer. -/
def multiplier : Fin 19 → Coefficient :=
  ![0, 1/2, -1, -1, 1/2, 1/2, 1, 1/2, -(1/2), -(1/2), -(1/2),
    1, -(1/2), 1, -(1/2), -1, -1, 1/2, 1/2]

-- The edge and vertex Euler factors cancel in each of the nineteen products.
/-- Fixed-colour contraction on every enumerated top stratum. -/
theorem weight_eq (e b : Coefficient) (he : e ≠ 0) (j : Fin 19) :
    weight e b (profile (representative j)) = multiplier j * b ^ 2 := by
  rw [profiles_checked]
  fin_cases j <;> norm_num [weight, profiles, multiplier, translation, leg, flag, he] <;>
    field_simp

end AxiomaticGW.GKM.EllipticPairTopProfiles

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs

/-! # Unmarked genus-two Bernoulli graph profiles

A connected diagonal graph has a single fixed-point color. No external
legs occur, so the remaining data consist of vertex genera and kappa
exponents, ordered flag powers and the decorated symmetry divisor.
-/

@[expose] public section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

open EquivariantCoefficients
open GenusTwoClassicalCubic (vertex flag)

/-- Discrete data determining the weight through codimension three. -/
structure Profile where
  /-- Vertex genus followed by the powers of κ₁, κ₂ and κ₃. -/
  vertices : List (ℕ × ℕ × ℕ × ℕ)
  /-- Cotangent powers on the two ordered flags of each edge. -/
  flags : List (ℕ × ℕ)
  /-- Order of the automorphism group preserving all decorations. -/
  symmetry : ℕ
deriving DecidableEq

/-- Read the profile directly from the chosen decorated representative. -/
def profile (G : DecoratedStableGraph (Fin 0)) : Profile :=
  ⟨List.ofFn (fun v ↦ (G.graph.genus v, G.kappaPower v 1, G.kappaPower v 2, G.kappaPower v 3)),
    List.ofFn (fun j ↦ (G.halfEdgePsiPower j 0, G.halfEdgePsiPower j 1)),
    G.automorphismCount⟩

/-- Single-color contribution with tangent Euler class `e` and linear and
cubic logarithm coefficients `b` and `c`. The symmetry divisor occurs once. -/
noncomputable def weight (e b c : Coefficient) (G : Profile) : Coefficient :=
  (G.vertices.map (fun v ↦ e⁻¹ * e ^ v.1 * vertex b c v.2)).prod *
    (G.flags.map (flag e b c)).prod / G.symmetry

end AxiomaticGW.GKM.UnmarkedGenusTwoDiagonal

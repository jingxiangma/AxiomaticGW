/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoCubic
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalQuadratic
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoHodgeSquare
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoRaw

/-! # The entire unmarked genus-two class of a native tangent jet

The two boundary restrictions do not determine codimension three. Here the
raw top volumes, the Hodge integral and detection in top degree determine
that term. The result concerns the classical curve coefficient only.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open EquivariantCoefficients PrimitiveNovikovWindow
open GiventalEllipticTwoFrame (handleStable)
open UnmarkedGenusTwoHodge
open EquivariantCalibrationReplay GiventalGraphAction
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog)

variable (X : SurfaceTarget) (a : Fin 0 → Index X → Coefficient)

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z}

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable
local notation "M" => Z 2 (Fin 0)
local notation "I" => G.elliptic.integration

/-- Geometric inputs beyond the formal loop group identities. All realizations,
gluing maps, Chern classes and integration maps use the same family. -/
structure Geometry (G : GiventalSmallSplits.Geometry Z) where
  /-- Boundary data and the Hodge polynomial used on both normalizations. -/
  geometry : GenusTwoGeometry G
  /-- Elliptic volume and unit laws. -/
  unit : UnitGeometry G
  /-- The ordered nonseparating pushforward realizes the raw graph operation. -/
  nonseparating : (Z 1 (Option (Option (Fin 0)))).NonseparatingCompatible
    (Z 2 (Fin 0)) G.elliptic.irr s
  /-- The ordered separating pushforward realizes the raw graph operation. -/
  separating : (Z 1 (Option (Fin 0))).SeparatingCompatible (Z 1 (Option (Fin 0)))
    (Z 2 (Fin 0 ⊕ Fin 0)) G.elliptic.sep t t
  /-- Geometric vanishing of the three cubic monomial relations. -/
  relations : Relations M
  /-- The quadratic Mumford relation for this same Hodge polynomial. -/
  mumford : first geometry.chern ^ 2 = 2 * second geometry.chern
  /-- Integration detects classes in top degree. -/
  detect : ∀ z ∈ (C.H 2 (Fin 0)).degree 3, G.elliptic.integration.integrate 2 _ s z = 0 → z = 0

variable (B : Geometry G)

local notation "H" => B.geometry.chern

/-- The undetected term on the two boundaries is a multiple of λ₁λ₂. -/
theorem cubic_eq :
    cubic X a M = ∑ i, (request X).euler i •
      ((576 * diagonal X i ^ 3 + 120 * cubicLog X i) • (first H * second H)) := by
  apply sub_eq_zero.mp
  apply B.detect
  · refine Submodule.sub_mem _ (cubic_degree X a M) (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (first_second_degree H))
  rw [map_sub, integral_cubic B.geometry B.unit B.nonseparating B.separating X a B.relations,
    map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    top B.geometry B.unit (hirr G B.nonseparating) (hsep B.geometry B.separating)]
  ring

/-- Equality as cohomology classes on the ambient moduli space, before integration. -/
theorem comparison :
    graphClass (certifiedJet X 3) 2 M a = (SurfaceHodgeCohFT.theory X H).omega 2 _ s a := by
  have hs := square B.geometry B.unit (hirr G B.nonseparating) (hsep B.geometry B.separating)
    (h7 G B.nonseparating) (h3 B.geometry B.unit B.separating)
  rw [split, UnmarkedGenusTwoDiagonal.through_two X a M B.geometry.relations
    B.geometry.fundamental B.geometry.picard (first H) B.geometry.ambientHodge hs,
    cubic_eq X a B, expansion X H B.mumford, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_add _ _ _).symm

end AxiomaticGW.GKM.UnmarkedGenusTwo

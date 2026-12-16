/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoWeights
public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoGeometry
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingElliptic

/-! # Raw nodal integrals for the unmarked genus-two top degree

Each nonseparating column is the proper pushforward of an elliptic
column. Each separating column integrates on the two elliptic factors.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open EquivariantCoefficients PrimitiveNovikovWindow
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoHandleCut (labels)
open TautologicalStratum
open StrataModule (basis)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable
local notation "f" => GiventalGenusTwoHandle.flagsStable (Fin 0)
local notation "e₀" => Equiv.symm (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z} (J : GenusTwoGeometry G) (U : UnitGeometry G)
    (hN : (Z 1 (Option (Option (Fin 0)))).NonseparatingCompatible (Z 2 (Fin 0)) G.elliptic.irr s)
    (hF : (Z 1 (Option (Fin 0))).SeparatingCompatible (Z 1 (Option (Fin 0)))
      (Z 2 (Fin 0 ⊕ Fin 0)) G.elliptic.sep t t)

local notation "I" => G.elliptic.integration
local notation "M" => Z 2 (Fin 0)
local notation "V₁" => Z 1 (Option (Fin 0))
local notation "ξ" => G.elliptic.psi.psi 1 _ handleStable none

include U hN in
private theorem loop_volume (i : Fin 19) :
    (I).integrate 2 _ s ((M).map (basis (close i))) = EllipticPairTopVolumes.volume i := by
  rw [close, hN, G.elliptic.irr.integrate_push 1, G.relabel GiventalEllipticTwoFrame.stable f
    labels (by decide), (I).integrate_rename]
  exact EllipticPairTopVolumes.integral G.elliptic U.ellipticVolumes U.ellipticTop i

include J hF in
private theorem bridge_volume (x y : TautologicalStratum 1 (Option (Fin 0))) :
    (I).integrate 2 _ s ((M).map (basis (bridge x y))) =
      (I).integrate 1 _ t ((V₁).map (basis x)) * (I).integrate 1 _ t ((V₁).map (basis y)) := by
  rw [← (I).integrate_rename 2 _ _ s (handleStable.separating t) e₀, ← J.relabel,
    bridge, relabel_trans, Equiv.self_trans_symm, relabel_refl, hF,
    G.elliptic.sep.integrate_push 1 1, (I).tensorIntegral_tmul]

include U in
private theorem elliptic_volume : (I).integrate 1 _ t ξ = 1 / 24 := by
  have h := EllipticPairVolumes.integral G.elliptic.forget G.elliptic.sep G.elliptic.irr
    G.elliptic.psi U.ellipticVolumes t (Pi.single none 1) 0 (by decide)
  rw [G.elliptic.psi.monomial_single, pow_one, pow_zero, mul_one, show EllipticPairVolumes.moment
    (Pi.single none 1 : Option (Fin 0) → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  exact h

include J U hN hF in
/-- The twenty-one nodal columns include seven formal zeros. -/
theorem nodal_volume (i : Fin 24) (hi : 3 ≤ i.val) :
    (I).integrate 2 _ s ((M).map (basis (columns i))) = (mass i : Coefficient) / 5760 := by
  obtain ⟨hk, hp, _⟩ := GiventalGenusTwoSeparating.elliptic_realization
    G.elliptic G.operations (J.laws U)
  rw [G.left] at hk hp
  have hu : (I).integrate 1 _ t ((V₁).map (basis (fundamental 1 _ t))) = 0 := by
    rw [← G.left, G.elliptic.elliptic_component_one]
    exact (I).integrate_of_degree_ne 1 _ t 0 1 SetLike.GradedOne.one_mem (by decide)
  fin_cases i <;> first | (exfalso; exact (by decide : ¬ 3 ≤ _) hi) |
    norm_num [columns, mass, loop_volume U hN, bridge_volume J hF, hk, hp, hu,
      elliptic_volume U, EllipticPairTopVolumes.volume]
  all_goals rfl

end AxiomaticGW.GKM.UnmarkedGenusTwo

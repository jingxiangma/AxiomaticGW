/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoRelations
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonal

/-! # The cubic part of the classical unmarked graph class

Use the complete decorated frame and raw intersection numbers. No top
degree detection or Mumford square relation is needed for the integral.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open EquivariantCoefficients PrimitiveNovikovWindow
open GiventalEllipticTwoFrame (handleStable)
open TautologicalStratum
open StrataModule (basis)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z} (J : GenusTwoGeometry G) (U : UnitGeometry G)
    (hN : (Z 1 (Option (Option (Fin 0)))).NonseparatingCompatible (Z 2 (Fin 0)) G.elliptic.irr s)
    (hF : (Z 1 (Option (Fin 0))).SeparatingCompatible (Z 1 (Option (Fin 0)))
      (Z 2 (Fin 0 ⊕ Fin 0)) G.elliptic.sep t t)

local notation "I" => G.elliptic.integration
local notation "M" => Z 2 (Fin 0)

open EquivariantCalibrationReplay GiventalGraphAction
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog)
open UnmarkedGenusTwoDiagonal (coefficient_eq weight profile)

variable (X : SurfaceTarget) (a : Fin 0 → Index X → Coefficient)

local notation "L" => factors (certifiedJet X 3)

/-- Top sector before integration, including the seven formal columns. -/
def cubic (R : StrataRealization C 2 (Fin 0)) : C.H 2 (Fin 0) :=
  ∑ j, (L).stratumCoefficient (columns j) a • R.map (basis (columns j))

theorem cubic_degree (R : StrataRealization C 2 (Fin 0)) :
    cubic X a R ∈ (C.H 2 (Fin 0)).degree 3 := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact columns_codimension j ▸ R.map_basis_degree (columns j)

/-- Exact partition by codimension, valid for every realization. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (value : TautologicalStratum 2 (Fin 0) → A) :
    ∑ x ∈ boundedStrata (Fin 0) 2 3, value x =
      (∑ x ∈ boundedStrata (Fin 0) 2 2, value x) + ∑ j, value (columns j) := by
  have h : (boundedStrata (Fin 0) 2 3).filter (fun x ↦ x.codimension ≠ 3) =
      boundedStrata (Fin 0) 2 2 := by
    ext x
    rw [Finset.mem_filter, mem_boundedStrata, mem_boundedStrata]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ x.codimension = 3),
    ← complete_frame, h, Finset.sum_image (fun i _ j _ e ↦ columns_injective e), add_comm]

/-- The split uses the full bounded graph sum and no geometric relations. -/
theorem split (R : StrataRealization C 2 (Fin 0)) :
    graphClass (certifiedJet X 3) 2 R a =
      (∑ x ∈ boundedStrata (Fin 0) 2 2, (L).stratumCoefficient x a • R.map (basis x)) +
        cubic X a R :=
  sum_frame (fun x ↦ (L).stratumCoefficient x a • R.map (basis x))

private theorem coefficient (j : Fin 24) :
    (L).stratumCoefficient (columns j) a =
      ∑ i, weight ((request X).euler i) (diagonal X i) (cubicLog X i)
        (profile (representative j)) := by
  rw [← columns_eq]
  apply coefficient_eq
  have h := columns_codimension j
  rw [← columns_eq] at h
  exact h.le

include J U hN hF

/-- Evaluate the degree-three part of the actual order-three Bernoulli graph action. -/
theorem integral_cubic (hz : Relations M) :
    (I).integrate 2 _ s (cubic X a M) =
      ∑ i, (request X).euler i * (576 * diagonal X i ^ 3 + 120 * cubicLog X i) / 5760 := by
  simp only [cubic, map_sum, map_smul, smul_eq_mul, volume J U hN hF hz,
    coefficient X a, ← mul_div_assoc, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  exact congrArg (· / (5760 : Coefficient)) (Finset.sum_congr rfl fun i _ ↦
    weighted_sum _ _ _ ((certifiedJet X 3).euler_ne i))

/-- Top degree detection turns the seven vanishing moments into class identities. -/
theorem formal_zero
    (detect : ∀ z ∈ (C.H 2 (Fin 0)).degree 3, (I).integrate 2 _ s z = 0 → z = 0)
    (j : Fin 24) (hj : 17 ≤ j.val) : (M).map (basis (columns j)) = 0 := by
  apply detect
  · exact columns_codimension j ▸ (M).map_basis_degree (columns j)
  rw [nodal_volume J U hN hF j (by omega), show mass j = 0 by
    fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ 17 ≤ _) hj)]
  rw [Nat.cast_zero, zero_div]

end AxiomaticGW.GKM.UnmarkedGenusTwo

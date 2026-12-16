/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoNodal

/-! # Three relations determine the remaining genus-two volumes

The rows have indices 0, 2 and 5 in the pinned monomial FZ matrix.
The seven formal columns absent from admcycles carry zero coefficients.
The geometric vanishing of these relations remains an input.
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

open RelationCertificate

/-- Ordered rational coordinates in the full raw frame. -/
def rows : Fin 3 → Coordinates 24 :=
  ![![0, -60, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -30, -30, 42, 0, 0, 3, 3, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![51840, 17280, -1800, -3600, 27720, 0, 864, 360, -2520, 0, 0, 360,
      0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Vanishing in the supplied realization, independently of the offline search. -/
def Relations (R : StrataRealization C 2 (Fin 0)) : Prop :=
  ∀ i, R.map (interpret columns (rows i)) = 0

private theorem solve (v : Fin 24 → Coefficient)
    (hn : ∀ j : Fin 24, 3 ≤ j.val → v j = (mass j : Coefficient) / 5760)
    (hr : ∀ k, ∑ j, algebraMap ℚ Coefficient (rows k j) * v j = 0)
    (i : Fin 24) : v i = (mass i : Coefficient) / 5760 := by
  let w (j : Fin 24) := if j.val < 3 then v j else (mass j : Coefficient) / 5760
  have hw : v = w := by
    funext j
    unfold w
    split
    · rfl
    · exact hn j (by omega)
  have r₀ := hr 0
  have r₁ := hr (Fin.succ 0)
  have r₂ := hr (Fin.succ (Fin.succ 0))
  rw [hw] at r₀ r₁ r₂
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, rows, w, mass, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ] at r₀ r₁ r₂
  norm_num at r₀ r₁ r₂
  have v₁ : v 1 = 24 / 5760 := by linear_combination -r₀ / 60
  have v₂ : v 2 = 86 / 5760 := by linear_combination -r₁ / 30 - v₁
  have v₀ : v 0 = 5 / 5760 := by linear_combination r₂ / 51840 - v₁ / 3 + (5 / 144) * v₂
  by_cases hi : 3 ≤ i.val
  · exact hn i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · simpa only [show mass 0 = 5 by rfl, Nat.cast_ofNat] using v₀
  · simpa only [show mass 1 = 24 by rfl, Nat.cast_ofNat] using v₁
  · simpa only [show mass 2 = 86 by rfl, Nat.cast_ofNat] using v₂

attribute [local instance] strataRealizationModule

include J U hN hF in
/-- Raw volumes before dividing by decorated graph symmetry orders. -/
theorem volume (hz : Relations M) (i : Fin 24) :
    (I).integrate 2 _ s ((M).map (basis (columns i))) = (mass i : Coefficient) / 5760 := by
  refine solve _ (nodal_volume J U hN hF) ?_ i
  intro k
  have h := congrArg ((I).integrate 2 _ s) (hz k)
  simp only [interpret_apply, map_sum, map_smul, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_eq_mul, ← map_smul]
  rfl

end AxiomaticGW.GKM.UnmarkedGenusTwo

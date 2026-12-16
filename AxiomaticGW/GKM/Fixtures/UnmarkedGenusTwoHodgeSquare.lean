/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoHodge

/-! # The Hodge square in the unmarked quadratic frame

Apply the projection formula to each ordered boundary in the Picard
discriminant. On the separating locus the two component classes push to
the same column since there are no retained markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoHodge

open EquivariantCoefficients GiventalGenusTwoBoundary
open GiventalEllipticTwoFrame (handleStable)
open PrimitiveNovikovWindow (GenusTwoGeometry UnitGeometry)
open AdmcyclesGenusTwo (columns)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    {G : GiventalSmallSplits.Geometry Z} (J : GenusTwoGeometry G) (U : UnitGeometry G)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable
local notation "e₀" => Equiv.symm (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)
local notation "M" => Z 2 (Fin 0)
local notation "F" => G.elliptic.sep
local notation "N" => G.elliptic.irr
local notation "ξ" => G.elliptic.psi.psi 1 (Option (Fin 0)) handleStable none
local notation "ρ" => C.rename 2 (Fin 0) (Fin 0 ⊕ Fin 0) s (handleStable.separating t) e₀

private theorem push_swap (y : C.H 1 (Option (Fin 0))) :
    (F).push 1 1 _ _ t t (1 ⊗ₜ[Coefficient] y) = (F).push 1 1 _ _ t t (y ⊗ₜ[Coefficient] 1) := by
  have h := (F).push_swap 1 1 _ _ t t (y ⊗ₜ[Coefficient] 1)
  rw [TensorProduct.comm_tmul,
    show Equiv.sumComm (Fin 0) (Fin 0) = Equiv.refl _ by ext i; exact isEmptyElim i,
    C.rename_refl] at h
  exact h

include U in
/-- Raw two-loop and separating cotangent columns give the entire square
of the first Chern class, independently of the second Chern class. -/
theorem square
    (hirr : (M).map (basis irr) = (N).push 1 _ s 1)
    (hsep : ρ ((M).map (basis sep)) = (F).push 1 1 _ _ t t 1)
    (h7 : (M).map (basis (columns 7)) =
      (N).push 1 _ s ((N).push 0 _ (GiventalGenusTwoHandle.flagsStable (Fin 0)) 1))
    (h3 : ρ ((M).map (basis (columns 3))) = (F).push 1 1 _ _ t t (ξ ⊗ₜ[Coefficient] 1)) :
    first J.chern ^ 2 = (1 / 480 : Coefficient) • (M).map (basis (columns 7)) +
      (1 / 5 : Coefficient) • (M).map (basis (columns 3)) := by
  have h₀ : first J.chern = J.picard.hodge := J.ambientHodge.symm
  have h₁ : first J.chern * (M).map (basis irr) =
      (1 / 24 : Coefficient) • (M).map (basis (columns 7)) := by
    rw [h₀, hirr, ← (N).projection_formula 1, J.handleHodge U, mul_one,
      GiventalGenusTwoHandleMoments.line, map_smul, h7, map_div₀, map_one, map_ofNat]
  have h₂ : first J.chern * (M).map (basis sep) =
      (2 : Coefficient) • (M).map (basis (columns 3)) := by
    apply (ρ).injective
    rw [map_mul, hsep, ← (F).projection_formula 1 1, mul_one, h₀, map_smul, h3]
    change (F).push 1 1 _ _ t t (GiventalGenusTwoSeparating.pull C
      (J.separating U).picard.hodge) = _
    rw [(J.separating U).hodge, map_add, push_swap (G := G), two_smul]
  calc
    _ = (1 / 20 : Coefficient) • (first J.chern * ((20 : Coefficient) • first J.chern)) := by
      rw [mul_smul_comm, smul_smul, show (1 / 20 : Coefficient) * 20 = 1 by norm_num,
        one_smul, pow_two]
    _ = _ := by
      rw [discriminant, mul_add, mul_smul_comm, h₁, h₂, smul_add,
        smul_smul, smul_smul, smul_smul,
        show (1 / 20 : Coefficient) * (1 / 24) = 1 / 480 by norm_num,
        show (1 / 20 : Coefficient) * 2 * 2 = 1 / 5 by norm_num]

end AxiomaticGW.GKM.UnmarkedGenusTwoHodge

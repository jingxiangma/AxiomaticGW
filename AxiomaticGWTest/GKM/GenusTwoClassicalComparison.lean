/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalUnit

/-! # Regressions for the full genus-two degree-zero surface graph -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalComparison
open AxiomaticGW GKM EquivariantCoefficients TensorProduct
open GenusTwoClassicalComparison AdmcyclesHodgeStrataCandidates
open EquivariantCalibrationReplay (request)

noncomputable section

/-- The concrete quotient by the two archived families of original rows. -/
abbrev π₀ := StrataModule.quotientMk originalRelations

/-- All nine ordered entries per degree retain the two distinct exceptional columns. -/
example :
    graph π₀ .blowupTwo ((request .blowupTwo).restrictions.col 2) =
        archive π₀ .blowupTwo ((request .blowupTwo).restrictions.col 2) ∧
    graph π₀ .blowupTwo ((request .blowupTwo).restrictions.col 3) =
        archive π₀ .blowupTwo ((request .blowupTwo).restrictions.col 3) :=
  ⟨quotient _ _, quotient _ _⟩

/-- Summation cancels every pole. The signed leading character vanishes precisely
in the middle example and the second Hodge multipliers are nine, eight and seven. -/
example :
    graph π₀ .plane (fun _ ↦ 1) =
        (x^2-x*y+y^2) ⊗ₜ[ℚ] π₀ raw00Degree0 + (9 : Coefficient) ⊗ₜ[ℚ] π₀ raw02Degree2 ∧
    graph π₀ .hirzebruchOne (fun _ ↦ 1) = (8 : Coefficient) ⊗ₜ[ℚ] π₀ raw02Degree2 ∧
    graph π₀ .blowupTwo (fun _ ↦ 1) =
        (-(x^2-x*y+y^2)) ⊗ₜ[ℚ] π₀ raw00Degree0 + (7 : Coefficient) ⊗ₜ[ℚ] π₀ raw02Degree2 := by
  simp only [unit_graph π₀ _ quotient_relations,
    HodgeDegreeZeroStrataSpecialization.leadingCharacter, map_neg, map_zero, map_add, map_sub,
    map_mul, map_pow, embed_X_zero, embed_X_one,
    SurfaceTarget.blowups, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, TensorProduct.zero_tmul,
    zero_add]
  norm_num

end
end AxiomaticGWTest.GKM.GenusTwoClassicalComparison

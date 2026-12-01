/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalComparison
public import AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroStrataSpecialization

/-! # Closed form of the genus-two degree-zero unit graph on the three surfaces -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalComparison
open EquivariantCoefficients TensorProduct GenusTwoLocalizationClass
open HodgeDegreeZeroRawAssembly AdmcyclesHodgeStrataCandidates
open HodgeDegreeZeroStrataSpecialization (leadingCharacter)
open GenusTwoClassicalDivisor (coefficients)
open HodgeDegreeZeroRegularity

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V) (X : SurfaceTarget)

private theorem archive_unit_collected : archive ev X (fun _ ↦ 1) =
    (∑ i, coefficients X i 0 0) ⊗ₜ[ℚ] ev raw00Degree0 +
    (∑ i, (coefficients X i 0 1 + coefficients X i 1 0)) ⊗ₜ[ℚ] ev raw01Degree1 +
    (∑ i, (coefficients X i 0 2 + coefficients X i 2 0)) ⊗ₜ[ℚ] ev raw02Degree2 +
    (∑ i, coefficients X i 1 1) ⊗ₜ[ℚ] ev raw11Degree2 +
    (∑ i, (coefficients X i 1 2 + coefficients X i 2 1)) ⊗ₜ[ℚ] ev raw12Degree3 +
    (∑ i, coefficients X i 2 2) ⊗ₜ[ℚ] ev raw22Degree4 := by
  simp only [archive, one_mul, sum_rawComponent, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    raw_single_factor_one_symm, raw_single_factor_two_symm,
    ← AdmcyclesHodgeStrataIsomorphisms.raw_ordered_degree3_equal, Finset.sum_add_distrib,
    TensorProduct.sum_tmul, TensorProduct.add_tmul]
  abel

/-- Fixed-point cancellation in the entire finite unit graph, modulo only the original
cubic and quartic witnesses. The constant multiplier of the raw second Hodge class
is respectively nine, eight and seven. -/
theorem unit_graph (R : PacketRelations ev) :
    graph ev X (fun _ ↦ 1) =
      embed (leadingCharacter X) ⊗ₜ[ℚ] ev raw00Degree0 +
      (9 - (X.blowups : Coefficient)) ⊗ₜ[ℚ] ev raw02Degree2 := by
  rw [graph_eq_archive ev X R, archive_unit_collected]
  cases X
  all_goals simp only [coefficients]
  all_goals first
    | rw [Plane.sum_constant, Plane.sum_lambda1,
        Plane.sum_lambda2, Plane.sum_lambda1Squared,
        Plane.sum_mixed, Plane.sum_lambda2Squared]
    | rw [OneBlowup.sum_constant,
        OneBlowup.sum_lambda1, OneBlowup.sum_lambda2,
        OneBlowup.sum_lambda1Squared, OneBlowup.sum_mixed,
        OneBlowup.sum_lambda2Squared]
    | rw [TwoBlowups.sum_constant,
        TwoBlowups.sum_lambda1, TwoBlowups.sum_lambda2,
        TwoBlowups.sum_lambda1Squared, TwoBlowups.sum_mixed,
        TwoBlowups.sum_lambda2Squared]
  all_goals
    simp only [HodgeDegreeTwoRawRelation.raw_degree_two_equal, two_smul, map_add,
      TensorProduct.tmul_add, TensorProduct.zero_tmul, add_zero, zero_add,
      leadingCharacter, SurfaceTarget.blowups, map_neg, map_add, map_sub, map_mul, map_pow,
      map_zero, embed_X_zero, embed_X_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    simp only [add_assoc, ← TensorProduct.add_tmul]
    norm_num

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- Under the unit and second-class identifications, the polynomial part multiplies the
fundamental class and the remaining term is exactly the indicated multiple of λ₂. -/
theorem realized_unit (R : PacketRelations (A 2 (Fin 1)).map)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (hu : (A 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)) = 1) :
    graph (A 2 (Fin 1)).map X (fun _ ↦ 1) =
      embed (leadingCharacter X) ⊗ₜ[ℚ] (1 : C.H 2 (Fin 1)) +
      (9 - (X.blowups : Coefficient)) ⊗ₜ[ℚ] (D.second 1 : C.H 2 (Fin 1)) := by
  rw [unit_graph _ X R, AdmcyclesHodgeStrataNormalization.raw_0_0_degree0_eq_fundamental,
    hu, ← S.second]

end
end AxiomaticGW.GKM.GenusTwoClassicalComparison

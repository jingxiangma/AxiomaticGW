/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicRows
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicHodge

/-! # The two original genus-two cubic Hodge packets and the geometric double-loop boundary -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open RelationCertificate AdmcyclesHodgeStrataCandidates AdmcyclesHodgeStrataIsomorphisms
open GenusTwoClassicalCubicRows GenusTwoHodgeNormalization GenusTwoLocalizationClass

/-- The 44 held isomorphism classes occupy their original admcycles source columns. -/
theorem held_columns (i : Fin 44) : representatives i = columns (indices i) := by
  fin_cases i <;> first
    | rfl
    | apply TautologicalStratum.mk_eq_mk_of_isomorphic?
      simp only [DecoratedStableGraph.toDecoration_eq_mk]
      decide +kernel

/-- Both ordered native packets are the actual interpreted degree-three coordinate vector. -/
theorem interpret_hodge : interpret columns hodge = raw12Degree3 ∧
    interpret columns hodge = raw21Degree3 := by
  have hw : (∑ j, Pi.single (indices j) (collectedCoordinates j)) = hodge := by
    funext i
    revert i
    decide +kernel
  have h := interpret_grouped representatives columns indices collectedCoordinates held_columns
  rw [hw] at h
  exact ⟨h.symm.trans raw_1_2_eq_collected.symm, h.symm.trans raw_2_1_eq_collected.symm⟩

/-- The independent boundary column is the geometric double normalization of the
separating node, including the marking on its original component. -/
theorem boundary_stratum : columns 47 = bothRefinements.stratum := by
  apply TautologicalStratum.mk_eq_mk_of_isomorphic?
  simp only [DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

theorem interpret_boundary :
    interpret columns boundary = StrataModule.basis bothRefinements.stratum := by
  simp only [boundary, interpret_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, boundary_stratum]

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

private theorem mapped_residual (v : Coordinates 49) (w : Certificate 45)
    (hw : check rows v w = true) (hv : ∀ i, w.weights i ≠ 0 → ev (interpret columns (rows i)) = 0) :
    ev (interpret columns v) = 0 := by
  rw [← (check_eq_true_iff rows v w).mp hw, interpret_combination, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hi : w.weights i = 0
  · rw [hi, zero_smul]
  · rw [hv i hi, smul_zero]

/-- One cubic logarithm in the original graph frame is 120 times either held product
under vanishing of just the original rational relations in its witness. -/
theorem cubic_packet
    (hw : ∀ i, cubicWitness.weights i ≠ 0 → ev (interpret columns (rows i)) = 0) :
    ev (interpret columns cubic) = (120 : ℚ) • ev raw12Degree3 := by
  have h := mapped_residual ev _ _ cubic_checked hw
  rw [map_sub, map_smul, interpret_hodge.1, map_sub, map_smul, sub_eq_zero] at h
  exact h

/-- The three repeated linear factors already agree with the held packet in free strata. -/
theorem triple_packet : interpret columns triple = (576 : ℚ) • raw12Degree3 := by
  rw [triple_checked, map_smul, interpret_hodge.1]

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The class identified by all 230 original (1,2)/(2,1) occurrences is the actual
product λ₁λ₂ by the Picard row and Hodge normalization on the two boundary types. -/
theorem realized_hodge (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) (hb : bothRefinements.Compatible A F N)
    (hw : ∀ i, boundaryWitness.weights i ≠ 0 → (A 2 (Fin 1)).map (interpret columns (rows i)) = 0) :
    (A 2 (Fin 1)).map raw12Degree3 = (D.first 1 : C.H 2 (Fin 1)) * D.second 1 := by
  have h := mapped_residual (A 2 (Fin 1)).map _ _ boundary_checked hw
  rw [map_sub, map_smul, interpret_hodge.1, interpret_boundary, map_sub, map_smul,
    sub_eq_zero, bothRefinements.map_stratum_eq_classValue A F N hb] at h
  rw [hodge_boundary B E, ← h, smul_smul]
  norm_num

end AxiomaticGW.GKM.GenusTwoClassicalCubic

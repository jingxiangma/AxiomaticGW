/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs

/-! # Cubic comparison with the native one-marked genus-two GKM class -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open EquivariantCalibrationReplay EquivariantCoefficients TensorProduct
open GenusTwoClassicalCubicRows AdmcyclesHodgeStrataCandidates RelationCertificate
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent tangent_frame tangent_ne_zero)
open GenusTwoClassicalDivisor (coefficients coefficients_first)
open GenusTwoHodgeNormalization GenusTwoLocalizationClass
noncomputable section

variable (X : SurfaceTarget) (i : Index X)

private theorem ordered_cubic (f : Fin 3 → Fin 3 → Coefficient) (u v : Coefficient)
    (he : u * v ≠ 0) (hf : ∀ r s, f r s = HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient
      u v r s) : (f 1 2 + f 2 1) * f 0 0 = f 0 1 + f 1 0 := by
  norm_num [hf, HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient]
  field_simp [left_ne_zero_of_mul he, right_ne_zero_of_mul he]

/-- The ordered coefficients with total codimension three in the original GKM producer. -/
theorem coefficients_cubic : coefficients X i 1 2 + coefficients X i 2 1 =
    -((tangent X i 0)⁻¹ + (tangent X i 1)⁻¹) := by
  have hz : coefficients X i 0 0 = (request X).euler i := by
    cases X
    · exact (HodgeDegreeZeroFullCoefficientReplay.Plane.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.Plane.coefficient00_eq_requestEuler i)
    · exact (HodgeDegreeZeroFullCoefficientReplay.OneBlowup.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.OneBlowup.coefficient00_eq_requestEuler i)
    · exact (HodgeDegreeZeroFullCoefficientReplay.TwoBlowups.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.TwoBlowups.coefficient00_eq_requestEuler i)
  have h : (coefficients X i 1 2 + coefficients X i 2 1) * coefficients X i 0 0 =
      coefficients X i 0 1 + coefficients X i 1 0 := by
    cases X
    · exact ordered_cubic _ _ _
        (HodgeDegreeZeroCoefficientFormula.Plane.tangentProduct_ne_zero i)
        (HodgeDegreeZeroCoefficientFormula.Plane.coefficients_eq_orderedChern i)
    · exact ordered_cubic _ _ _
        (HodgeDegreeZeroCoefficientFormula.OneBlowup.tangentProduct_ne_zero i)
        (HodgeDegreeZeroCoefficientFormula.OneBlowup.coefficients_eq_orderedChern i)
    · exact ordered_cubic _ _ _
        (HodgeDegreeZeroCoefficientFormula.TwoBlowups.tangentProduct_ne_zero i)
        (HodgeDegreeZeroCoefficientFormula.TwoBlowups.coefficients_eq_orderedChern i)
  rw [hz, coefficients_first, (tangent_frame X i).1, (tangent_frame X i).2] at h
  field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1]
  linear_combination h

set_option maxRecDepth 5000 in
private theorem raw_three (r s : Fin 3) :
    AdmcyclesHodgeStrataNormalization.rawComponent r s 3 =
      if r.val + s.val = 3 then raw12Degree3 else 0 := by
  fin_cases r <;> fin_cases s
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact AdmcyclesHodgeStrataIsomorphisms.raw_ordered_degree3_equal.symm
  · rfl

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The sum over all nine ordered Hodge components of the native degree-three packet. -/
def archive (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ]
    ev (AdmcyclesHodgeStrataNormalization.rawComponent r s 3)

theorem graph_eq_archive (a : Index X → Coefficient)
    (hw : ∀ j, cubicWitness.weights j ≠ 0 → ev (interpret columns (rows j)) = 0) :
    graph X i ev a = archive X i ev a := by
  rw [graph_tangent X i ev a hw, archive]
  norm_num only [Fin.sum_univ_three, raw_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    if_true, if_false, map_zero, TensorProduct.tmul_zero, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, ← mul_add, coefficients_cubic, mul_neg]

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The vertex convention of the full-stable frame. Cotangent powers include both
external labels and flags. A component exceeding its own dimension has zero
vertex insertion, including the κ₁², κ₂ and κ₁ψ possibilities at an elliptic tail. -/
theorem component_zero (P : PsiClasses C) (U : ForgetfulPushforward C I)
    {g : ℕ} {S : Type} [Fintype S] (h : StableArity g S) (k₁ k₂ k₃ : ℕ) (p : S → ℕ)
    (hd : StableArity.dimension g S < k₁ + k₂ * 2 + k₃ * 3 + ∑ s, p s) :
    P.kappa U g S h 1 ^ k₁ * P.kappa U g S h 2 ^ k₂ * P.kappa U g S h 3 ^ k₃ *
      P.monomial g S h p = 0 := by
  apply C.eq_zero_of_dimension_lt g S h _ _ _ hd
  apply SetLike.mul_mem_graded _ (P.monomial_degree g S h p)
  apply SetLike.mul_mem_graded
  · apply SetLike.mul_mem_graded
    · simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k₁ (P.kappa_degree U g S h 1)
    · exact SetLike.pow_mem_graded k₂ (P.kappa_degree U g S h 2)
  · exact SetLike.pow_mem_graded k₃ (P.kappa_degree U g S h 3)

/-- Full fixed-point support for the original degree-three packet, realized by the
Picard and Hodge normalization laws on the separating and nonseparating divisors. -/
theorem realized (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) (hb : bothRefinements.Compatible A F N)
    (hw : ∀ j, boundaryWitness.weights j ≠ 0 ∨ cubicWitness.weights j ≠ 0 →
      (A 2 (Fin 1)).map (interpret columns (rows j)) = 0) (a : Index X → Coefficient) :
    (∑ i, graph X i (A 2 (Fin 1)).map a) =
      (∑ i, -(a i * ((tangent X i 0)⁻¹ + (tangent X i 1)⁻¹))) ⊗ₜ[ℚ]
        ((D.first 1 : C.H 2 (Fin 1)) * D.second 1) := by
  rw [TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro j _
  rw [graph_tangent X j _ a (fun k hk ↦ hw k (Or.inr hk)),
    realized_hodge B E hb (fun k hk ↦ hw k (Or.inl hk))]

end
end AxiomaticGW.GKM.GenusTwoClassicalCubic

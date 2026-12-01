/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticGraphs
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticCertificate
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubic

/-! # The one-marked genus-two top-degree toric graph and its native Hodge packet -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuartic
open EquivariantCoefficients TensorProduct RelationCertificate
open GenusTwoClassicalQuarticRows AdmcyclesHodgeStrataCandidates
open BlowupQuantumIdempotents (Index)
open GenusTwoClassicalDivisor (coefficients)
noncomputable section

variable (X : SurfaceTarget) (i : Index X)
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The fourth-order graph on the one-marked curve vanishes after the two
independent source witnesses, which act in the same raw graph frame. -/
theorem graph_zero (a : Index X → Coefficient)
    (hw : ∀ j, hodgeWitness.weights j ≠ 0 ∨ mixedWitness.weights j ≠ 0 →
      ev (interpret columns (rows j)) = 0) : graph X i ev a = 0 := by
  rw [graph_split, fourth_packet, map_smul, hodge_vanish ev (fun j hj ↦ hw j (Or.inl hj)),
    mixed_vanish ev (fun j hj ↦ hw j (Or.inr hj)), smul_zero, TensorProduct.tmul_zero,
    TensorProduct.tmul_zero, add_zero]


/-- Original nine ordered native components in top degree. -/
def archive (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ]
    ev (AdmcyclesHodgeStrataNormalization.rawComponent r s 4)

private theorem raw_four (r s : Fin 3) :
    AdmcyclesHodgeStrataNormalization.rawComponent r s 4 =
      if r = 2 ∧ s = 2 then raw22Degree4 else 0 := by
  fin_cases r <;> fin_cases s <;> rfl

theorem archive_top (a : Index X → Coefficient) :
    archive X i ev a = (a i * coefficients X i 2 2) ⊗ₜ[ℚ] ev raw22Degree4 := by
  have h₀ : (0 : Fin 3) ≠ 2 := by decide
  have h₁ : (1 : Fin 3) ≠ 2 := by decide
  simp [archive, raw_four, Fin.sum_univ_three, h₀, h₁]

/-- The finite graph and the uncollapsed 252-term native packet agree after replaying
both original PPZ certificates. Each underlying factorization uses the exact torus field. -/
theorem graph_eq_archive (a : Index X → Coefficient)
    (hw : ∀ j, hodgeWitness.weights j ≠ 0 ∨ mixedWitness.weights j ≠ 0 →
      ev (interpret columns (rows j)) = 0) :
    graph X i ev a = archive X i ev a := by
  rw [graph_zero X i ev a hw, archive_top, hodge_vanish ev (fun j hj ↦ hw j (Or.inl hj)),
    TensorProduct.tmul_zero]

/-- Free of any cohomology realization: the two original witnesses give the
comparison in the quotient by the explicitly indexed top-degree relations. -/
theorem quotient (a : Index X → Coefficient) :
    let π := StrataModule.quotientMk (relationSpan columns rows)
    graph X i π a = archive X i π a := by
  apply graph_eq_archive
  intro j _
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Local dimension vanishing for every possible vertex insertion in the
fourth-order graph frame, including all kappa indices through four. -/
theorem component_zero {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (P : PsiClasses C) (U : ForgetfulPushforward C I)
    {g : ℕ} {S : Type} [Fintype S] (h : StableArity g S) (k₁ k₂ k₃ k₄ : ℕ) (p : S → ℕ)
    (hd : StableArity.dimension g S < k₁ + k₂ * 2 + k₃ * 3 + k₄ * 4 + ∑ s, p s) :
    P.kappa U g S h 1 ^ k₁ * P.kappa U g S h 2 ^ k₂ * P.kappa U g S h 3 ^ k₃ *
      P.kappa U g S h 4 ^ k₄ * P.monomial g S h p = 0 := by
  apply C.eq_zero_of_dimension_lt g S h _ _ _ hd
  apply SetLike.mul_mem_graded _ (P.monomial_degree g S h p)
  apply SetLike.mul_mem_graded _ (SetLike.pow_mem_graded k₄ (P.kappa_degree U g S h 4))
  apply SetLike.mul_mem_graded _ (SetLike.pow_mem_graded k₃ (P.kappa_degree U g S h 3))
  apply SetLike.mul_mem_graded _ (SetLike.pow_mem_graded k₂ (P.kappa_degree U g S h 2))
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k₁ (P.kappa_degree U g S h 1)

/-- Any homogeneous higher-degree graph combination on the one-marked genus-two
curve vanishes by dimension. This uses no equations among top-degree generators. -/
theorem above_dimension {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} (A : StrataRealization C 2 (Fin 1)) {d : ℕ}
    (hd : 4 < d) {v : StrataModule 2 (Fin 1)} (hv : v ∈ StrataModule.degree d) : A.map v = 0 := by
  have h : StrataModule.degree d ≤ (StrataModule.dimensionRelations :
      Submodule ℚ (StrataModule 2 (Fin 1))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    apply StrataModule.basis_mem_dimensionRelations
    simpa only [hs, StableArity.dimension, Fintype.card_fin] using hd
  exact A.dimensionRelations_le_kernel (GenusTwoLocalizationClass.stable 1) (h hv)

end
end AxiomaticGW.GKM.GenusTwoClassicalQuartic

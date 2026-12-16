/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoWeights

/-! # Unmarked packet restrictions through dimension two

A graded map into a space of dimension two sees four lower terms and
the raw codimension-two sector. All moving products are formed in the
energy quotient before taking the specified curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization GiventalUnitBoundary
open GiventalGraphAction (Factors translation_zero translation_single_one)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "π" => project D E

open TautologicalStratum

open StrataModule (basis)
open AdmcyclesGenusTwo (columns columns_codimension)

variable (β : B) (hb : β ∈ D.bounded E) {C : StableCurveCohomology K}
    (Z : StrataRealization C 2 (Fin 0)) (a : Fin 0 → ι → NovikovSeries D K)

local notation "J" => Factors.truncate (factors c) hn
local notation "coeff" => coeffAt (D := D) (E := E) (K := K) (Subtype.mk β hb)

/-- The whole degree-two sector, retaining the original symmetry factors. -/
def quadratic : C.H 2 (Fin 0) :=
  ∑ i, coeff ((J).stratumCoefficient (columns i) a) • Z.map (basis (columns i))

theorem quadratic_degree :
    quadratic c hn β hb Z a ∈ (C.H 2 (Fin 0)).degree 2 := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have h := Z.map_basis_degree (columns i)
  rwa [columns_codimension] at h

/-- Both degree-one node terms carry the inverse of their order two symmetry. -/
theorem restrict_graph {V : Type*} [AddCommMonoid V] [Module K V]
    (f : C.H 2 (Fin 0) →ₗ[K] V)
    (hf : ∀ d > 2, ∀ x ∈ (C.H 2 (Fin 0)).degree d, f x = 0) :
    f (graphClass c β hb 2 Z a) =
      coeff (∑ i, π (h i)) • f (Z.map (basis unit)) +
      (coeff (∑ i, π (h i) * ∑ j, π (R 1 i j)) • f (Z.map (basis kappa)) +
        coeff (∑ i, π (h i) * π (R 1 i i)) •
          (algebraMap ℚ K (2 : ℚ)⁻¹ • f (Z.map (basis irr))) +
        coeff (∑ i, π (h i) * ∑ j, π (R 1 j i)) •
          (algebraMap ℚ K (2 : ℚ)⁻¹ • f (Z.map (basis sep)))) +
      f (quadratic c hn β hb Z a) := by
  rw [graphClass, GiventalBoundaryPrecision.map_sum_at _ hn _ _ _ _ hf,
    show Classical.decEq (Fin 0) = (inferInstance : DecidableEq (Fin 0)) from Subsingleton.elim _ _,
    sum_frame, unit_weight c, kappa_weight c hn, irr_weight c hn, sep_weight c hn]
  simp only [GiventalRefinementPacket.coeffAt_rational_mul, mul_smul, ← add_assoc]
  congr 1
  unfold quadratic
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Factors.truncate_stratumCoefficient _ _ _ (columns_codimension i).le]

/-- Move rational weights inside the bounded ring while retaining the full curve. -/
theorem mass_sum (m : Fin 8 → ℚ) :
    (∑ r, coeff ((J).stratumCoefficient (columns r) a) * algebraMap ℚ K (m r)) =
      coeff (∑ r, algebraMap ℚ _ (m r) * (J).stratumCoefficient (columns r) a) := by
  change _ = coeffAtLinear ⟨β, hb⟩ _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (algebraMap ℚ _ _)]
  exact (GiventalRefinementPacket.coeffAt_rational_mul ..).symm

end AxiomaticGW.GKM.GiventalGenusTwoBoundary

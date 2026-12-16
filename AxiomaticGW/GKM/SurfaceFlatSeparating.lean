/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceFlatMetric
public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.SurfaceSeparatingWeights

/-! # Convolution in a flat surface basis at a separating node

For a constant submitted metric the inverse pairing consumes no curve
degree. Both moving factors are still multiplied in the quotient before
extracting the requested coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovGraphAction
open TautologicalStratum GiventalNovikovEdge GiventalNovikovJet
open GiventalGraphAction (Factors)
open GiventalNodeFactorization (insertFlag)
open scoped TensorProduct

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {S U : Type} [Fintype S] [Fintype U] {C : StableCurveCohomology K}

/-- Scalar weights of both components are constant series in the common quotient. -/
local instance separatingFlatAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

private theorem two_components (c : GiventalNovikovJet.Certified D E n g h R T)
    (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C l (Option S)) (V : StrataRealization C r (Option U))
    {decS : DecidableEq (Option S)} {decU : DecidableEq (Option U)}
    (a : Option S → ι → NovikovSeries D K) (b : Option U → ι → NovikovSeries D K) :
    (∑ x ∈ @boundedStrata (Option S) _ decS l n,
      ∑ y ∈ @boundedStrata (Option U) _ decU r n,
      coeffAt ⟨β, hb⟩ ((factors c).stratumCoefficient x a * (factors c).stratumCoefficient y b) •
        (Z.map (StrataModule.basis x) ⊗ₜ[K] V.map (StrataModule.basis y))) =
    ∑ s : ↥(D.splittings β),
      graphClass c s.val.1 (split_bounded hb s.val s.property).1 l Z a ⊗ₜ[K]
      graphClass c s.val.2 (split_bounded hb s.val s.property).2 r V b := by
  classical
  rw [show decS = Classical.decEq _ from Subsingleton.elim _ _,
    show decU = Classical.decEq _ from Subsingleton.elim _ _]
  simp only [graphClass, Factors.graphClass, coeffAt_mul, Finset.sum_smul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

private theorem exchange {A B I M : Type*} [Fintype I] [AddCommMonoid M]
    (s : Finset A) (t : Finset B) (f : A → B → I → I → M) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ x ∈ s, ∑ y ∈ t, f x y i j := by
  have commute (x : A) :
      (∑ y ∈ t, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ y ∈ t, f x y i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ ↦ commute x), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [DecidableEq B] [Algebra ℚ K] in
private theorem constant_factor (β : B) (hb : β ∈ D.bounded E)
    (z : K) (v : Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (project D E (NovikovSeries.C D z) * v) = z * coeffAt ⟨β, hb⟩ v :=
  (coeffAtLinear (K := K) ⟨β, hb⟩).map_smul z v

omit [Algebra ℚ K] [DecidableEq B] [DecidableEq ι] in
private theorem extract_basis (β : B) (hb : β ∈ D.bounded E)
    (w : ι → ι → K) (f : ι → ι → Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (∑ i, ∑ j, project D E (NovikovSeries.C D (w i j)) * f i j) =
    ∑ i, ∑ j, w i j * coeffAt ⟨β, hb⟩ (f i j) := by
  change coeffAtLinear ⟨β, hb⟩ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ constant_factor β hb _ _

/-- For any two graph sums the diagonal cut is precisely the convolution
over the two components with a single flat inverse Gram matrix. -/
theorem surface_separating_contraction_flat (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (η₀ : Matrix ι ι K) (hη : η = η₀.map (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C l (Option S)) (V : StrataRealization C r (Option U))
    (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K) :
    separatingCut c β hb Z V (fun s ↦ P *ᵥ a s) (fun t ↦ P *ᵥ b t) =
    ∑ s : ↥(D.splittings β), ∑ j, ∑ k, η₀⁻¹ j k •
      (frame.surfaceClass c s.val.1 (split_bounded hb s.val s.property).1 l Z (insertFlag j a)
       ⊗ₜ[K] frame.surfaceClass c s.val.2 (split_bounded hb s.val s.property).2 r V
         (insertFlag k b)) := by
  classical
  simp only [separatingCut, frame.separating_basis_weight c,
    frame.surfaceInverseMetric_flat c η₀ hη, Matrix.map_apply, extract_basis, Finset.sum_smul,
    mul_smul]
  rw [exchange]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← Finset.smul_sum]
  rw [two_components]
  rfl

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified


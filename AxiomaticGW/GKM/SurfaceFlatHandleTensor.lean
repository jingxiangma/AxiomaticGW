/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.PacketBasisComparison
public import AxiomaticGW.GKM.SurfaceBasisContraction

/-! # Class-valued packet tensors in flat surface coordinates

A finite Novikov coefficient is multilinear over the equivariant ground
field on constant surface states. The resulting tensor retains the entire
cohomology class before multiplying by cotangents or integrating.
-/

@[expose] public noncomputable section
namespace AxiomaticGW

/-- Over a field the inverse of the Gram matrix of a perfect pairing is an
actual right inverse in every finite basis, as required by Casimir contraction. -/
theorem SymmetricPerfectPairing.gram_mul_inv {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Free K V] [Module.Finite K V] [Fintype ι] [DecidableEq ι]
    (π : SymmetricPerfectPairing K V) (b : Module.Basis ι K V) :
    LinearMap.BilinForm.toMatrix b π.form * (LinearMap.BilinForm.toMatrix b π.form)⁻¹ = 1 := by
  letI := π.isPerfPair
  apply Matrix.mul_nonsing_inv
  rw [isUnit_iff_ne_zero, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact (LinearMap.IsPerfPair.bijective_left π.form).injective

namespace GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients PacketDescendant
open GiventalNovikovGraphAction Matrix

variable {B ι S : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype S] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D Coefficient}
    {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient}

/-- The graph tensor on constant states in the submitted surface basis. -/
def flatTensor (_frame : Certified D E g P Q η u)
    (J : GiventalNovikovJet.Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S) :
    MultilinearMap Coefficient (fun _ : S ↦ ι → Coefficient) (C.H genus S) :=
  (graphTensor J β hb genus Z).compLinearMap fun _ ↦ flatRestriction P

variable (frame : Certified D E g P Q η u)
    (J : GiventalNovikovJet.Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S)

/-- Evaluation first inserts each state in curve degree zero and then uses
the certified, possibly moving, change of basis. -/
theorem flatTensor_apply (a : S → ι → Coefficient) :
    frame.flatTensor J β hb genus Z a =
      frame.surfaceClass J β hb genus Z (fun s i ↦ NovikovSeries.C D (a s i)) := by
  simp only [flatTensor, MultilinearMap.compLinearMap_apply, graphTensor_apply,
    surfaceClass, show ∀ x, flatRestriction P x = P *ᵥ (fun i ↦ NovikovSeries.C D (x i))
      from fun x ↦ funext (flatRestriction_apply x)]

/-- Applying the labelled cotangent powers and integrating gives the existing
coefficientwise ancestor tensor. -/
theorem flatTensor_ancestor (s : StableArity genus S) (ψ : PsiClasses C)
    (I : StableCurveIntegration C) (d : S → ℕ) :
    (I.integrate genus S s).compMultilinearMap
      ((CohFT.multiplyPsi ψ genus S s d).compMultilinearMap
        (frame.flatTensor J β hb genus Z)) =
      ancestorTensor (P := P) J s Z ψ I β hb d := rfl

end GKM.GiventalNovikovFrame.Certified
end AxiomaticGW

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalActionTensor
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Applying a moving metric before full-curve extraction

A scalar in the finite Novikov quotient acts on a graph class by distributing
the requested curve over the scalar and the graph. Both pieces belong to the
same energy window, including splittings with a zero component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open GiventalNovikovJet GiventalNovikovEdge GiventalGraphAction
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    {D : EffectiveCurveMonoid B} {E : ℕ}

omit [DecidableEq B] in
/-- Extract the product of two finite-window coefficients along all effective splittings. -/
theorem coeffAt_mul (β : B) (hb : β ∈ D.bounded E) (u v : Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (u * v) = ∑ b : ↥(D.splittings β),
      coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩ u *
      coeffAt ⟨b.val.2, (split_bounded hb b.val b.property).2⟩ v := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  change coeffAt ⟨β, hb⟩ (project D E f * project D E g) = _
  rw [← map_mul, coeffAt_project]
  change NovikovSeries.coeff D β (f * g) = _
  rw [NovikovSeries.coeff_mul, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg₂ (· * ·)
    (coeffAt_project ⟨b.val.1, (split_bounded hb b.val b.property).1⟩ f).symm
    (coeffAt_project ⟨b.val.2, (split_bounded hb b.val b.property).2⟩ g).symm

variable [Algebra ℚ K] [Fintype ι] [DecidableEq ι]
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {n genus : ℕ}
    {C : StableCurveCohomology K} {S : Type} [Fintype S]
local instance convolutionRatAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- A moving metric entry gives a convolution of complete graph classes at the
effective curve components. This holds independently of any gluing law. -/
theorem graphClass_weighted (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (u : Coefficients D K E) (Z : StrataRealization C genus S) (a : S → ι → NovikovSeries D K) :
    (factors c).graphClass (fun w ↦ coeffAt ⟨β, hb⟩ (u * w)) genus Z a =
      ∑ b : ↥(D.splittings β), coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩ u •
        graphClass c b.val.2 (split_bounded hb b.val b.property).2 genus Z a := by
  classical
  simp only [graphClass, Factors.graphClass, coeffAt_mul, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]

end AxiomaticGW.GKM.GiventalNovikovGraphAction

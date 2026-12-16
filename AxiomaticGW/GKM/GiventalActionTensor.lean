/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphTensor
public import AxiomaticGW.GKM.GiventalGraphAction
public import AxiomaticGW.GKM.GiventalNovikovGraphAction

/-! # Field and positive Novikov graph tensors

The raw-state leg maps are linear over the coefficient field or base ring.
Extraction of a completed effective-class coefficient is likewise linear on
the finite-energy quotient but need not preserve products.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The inverse-loop insertion at a marked leg as a linear functional on states. -/
def legLinear (e : ι → K) (R : ℕ → Matrix ι ι K) (p : ℕ) (i : ι) : (ι → K) →ₗ[K] K :=
  ∑ j, (e i * ((-1 : K)^p * R p j i) * (e j)⁻¹) • LinearMap.proj j

omit [DecidableEq ι] in
theorem legLinear_apply (e : ι → K) (R : ℕ → Matrix ι ι K) (p : ℕ) (i : ι) (a : ι → K) :
    legLinear e R p i a = leg e R p i a := by
  simp only [legLinear, leg, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

variable [Algebra ℚ K] {C : StableCurveCohomology K} {S : Type} [Fintype S]

/-- The complete field-valued action as a cohomology-valued tensor of all external states. -/
def graphTensor {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}
    (c : GiventalJet.Certified N e R T) (g : ℕ) (Z : StrataRealization C g S) :
    MultilinearMap K (fun _ : S ↦ ι → K) (C.H g S) :=
  (factors c).graphTensor (legLinear e R) (fun p i a ↦ (legLinear_apply e R p i a).symm)
    LinearMap.id g Z

theorem graphTensor_apply {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}
    (c : GiventalJet.Certified N e R T) (g : ℕ) (Z : StrataRealization C g S) (a : S → ι → K) :
    graphTensor c g Z a = graphClass c g Z a :=
  Factors.graphTensor_apply ..

end AxiomaticGW.GKM.GiventalGraphAction

namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open GiventalNovikovEdge GiventalNovikovJet

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}

/-- The finite-energy coefficient ring as an algebra over the ground coefficients. -/
@[reducible] def baseAlgebra (D : EffectiveCurveMonoid B) (K : Type*) [CommRing K] (E : ℕ) :
    Algebra K (Coefficients D K E) :=
  ((project D E).comp (NovikovSeries.C D)).toAlgebra

local instance tensorBaseAlgebra : Algebra K (Coefficients D K E) := baseAlgebra D K E

/-- The energy quotient projection is linear in constant ground scalars. -/
def projectLinear : NovikovSeries D K →ₗ[K] Coefficients D K E where
  toFun := project D E
  map_add' := map_add _
  map_smul' r f := by
    change project D E (fun β ↦ r * f β) = project D E (NovikovSeries.C D r) * project D E f
    rw [← map_mul]
    apply congrArg (project D E)
    apply NovikovSeries.ext D
    intro β
    exact (NovikovSeries.coeff_monomial_zero_mul D r f β).symm

/-- A retained Novikov coefficient is a ground-linear functional on the quotient. -/
def coeffAtLinear (β : {b // b ∈ D.bounded E}) : Coefficients D K E →ₗ[K] K where
  toFun := coeffAt β
  map_add' x y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change coeffAt β (project D E f + project D E g) = coeffAt β (project D E f) +
      coeffAt β (project D E g)
    rw [← map_add, coeffAt_project, coeffAt_project, coeffAt_project]
    rfl
  map_smul' r x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change coeffAt β (project D E (NovikovSeries.C D r) * project D E f) =
      r * coeffAt β (project D E f)
    rw [← map_mul, coeffAt_project, coeffAt_project]
    exact NovikovSeries.coeff_monomial_zero_mul D r f β.val

/-- Apply the moving inverse loop to a Novikov-valued state by a base-linear leg map. -/
def legLinear (g h : ι → NovikovSeries D K) (R : ℕ → Matrix ι ι (NovikovSeries D K))
    (p : ℕ) (i : ι) : (ι → NovikovSeries D K) →ₗ[K] Coefficients D K E :=
  ∑ j, (inverseLeg D E g h R p i j) • (projectLinear.comp (LinearMap.proj j))

variable [Algebra ℚ K] {g h : ι → NovikovSeries D K}
  {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
local instance tensorRatAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

theorem legLinear_apply (c : Certified D E N g h R T) (p : ℕ) (i : ι) (a : ι → NovikovSeries D K) :
    legLinear (E := E) g h R p i a = (factors c).leg p i a := by
  simp only [legLinear, factors, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.proj_apply, projectLinear, LinearMap.coe_mk, AddHom.coe_mk]

variable {S : Type} [Fintype S] {C : StableCurveCohomology K}

/-- The specified effective class, multilinear in each Novikov-valued marked state. -/
def graphTensor (c : Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S) :
    MultilinearMap K (fun _ : S ↦ ι → NovikovSeries D K) (C.H genus S) :=
  (factors c).graphTensor (legLinear g h R) (fun p i a ↦ (legLinear_apply c p i a).symm)
    (coeffAtLinear ⟨β, hβ⟩) genus Z

theorem graphTensor_apply (c : Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S) (a : S → ι → NovikovSeries D K) :
    graphTensor c β hβ genus Z a = graphClass c β hβ genus Z a :=
  GiventalGraphAction.Factors.graphTensor_apply ..

end AxiomaticGW.GKM.GiventalNovikovGraphAction

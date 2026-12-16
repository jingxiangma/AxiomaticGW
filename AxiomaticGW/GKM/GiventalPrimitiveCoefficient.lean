/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovClassical
public import AxiomaticGW.GKM.GiventalActionTensor

/-! # Extracting a primitive curve from a product of graph factors

If the only effective splittings of a nonzero class are the two with a zero
component, exactly one factor in any product carries that class. Every other
factor contributes its constant term, even in a larger energy window.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveCoefficient

open GiventalNovikovEdge (Coefficients project rationalAlgebra)
open GiventalNovikovGraphAction (coeffAt coeffAtLinear coeffAt_project)
open GiventalNovikovClassical (zeroCoeff zeroCoeff_project)

variable {B K A : Type*} [AddCancelCommMonoid B] [CommRing K]
    {D : EffectiveCurveMonoid B} {E : ℕ} {β : B} (hb : β ∈ D.bounded E)

/-- Extract a retained curve termwise in any finite sum. -/
theorem sum (s : Finset A) (f : A → Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (∑ i ∈ s, f i) = ∑ i ∈ s, coeffAt ⟨β, hb⟩ (f i) :=
  map_sum (coeffAtLinear ⟨β, hb⟩) f s

section Rational
variable [Algebra ℚ K]

/-- Use the quotient rational algebra when extracting symmetry factors. -/
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Rational graph multiplicities pass unchanged through coefficient extraction. -/
theorem rat_mul (q : ℚ) (x : Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (algebraMap ℚ (Coefficients D K E) q * x) =
      algebraMap ℚ K q * coeffAt ⟨β, hb⟩ x :=
  map_smul (coeffAtLinear ⟨β, hb⟩) (algebraMap ℚ K q) x

end Rational

variable [DecidableEq B] (hne : β ≠ 0) (hs : D.splittings β = {(0, β), (β, 0)})
include hne hs

/-- The two ordered effective splittings give the product rule at a primitive class. -/
theorem mul (x y : Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (x * y) =
      coeffAt ⟨β, hb⟩ x * zeroCoeff D E y + zeroCoeff D E x * coeffAt ⟨β, hb⟩ y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  change coeffAt ⟨β, hb⟩ (project D E f * project D E g) = _
  rw [← map_mul, coeffAt_project]
  change NovikovSeries.coeff D β (f * g) = coeffAt ⟨β, hb⟩ (project D E f) *
    zeroCoeff D E (project D E g) + zeroCoeff D E (project D E f) * coeffAt ⟨β, hb⟩ (project D E g)
  have hpair : (0, β) ≠ (β, 0) := fun e ↦ hne (congrArg Prod.snd e)
  rw [NovikovSeries.coeff_mul, hs, Finset.sum_pair hpair, add_comm, coeffAt_project,
    coeffAt_project, zeroCoeff_project, zeroCoeff_project]
  rfl

/-- One distinguished factor contributes the primitive coefficient. No division
by a constant term is required, so factors with zero constant term are allowed. -/
theorem prod [DecidableEq A] (s : Finset A) (f : A → Coefficients D K E) :
    coeffAt ⟨β, hb⟩ (∏ i ∈ s, f i) =
      ∑ i ∈ s, coeffAt ⟨β, hb⟩ (f i) * ∏ j ∈ s.erase i, zeroCoeff D E (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one (project D E), coeffAt_project,
      GiventalNovikovJet.coeff_one, if_neg hne]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul hb hne hs, map_prod, ih, Finset.sum_insert hi,
      Finset.erase_insert hi, Finset.mul_sum, add_right_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := fun e ↦ hi (e.symm ▸ hj)
    rw [Finset.erase_insert_of_ne hij, Finset.prod_insert
      (Finset.notMem_mono (Finset.erase_subset j s) hi), mul_left_comm]

end AxiomaticGW.GKM.GiventalPrimitiveCoefficient

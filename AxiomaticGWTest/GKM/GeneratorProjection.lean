/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorProjection

/-! # The ruling and twice the exceptional curve at energy two on F₁ -/

@[expose] public noncomputable section
namespace AxiomaticGWTest.GKM.GeneratorProjection

open AxiomaticGW AxiomaticGW.GKM
open SmallQuantumGeneratorComparison (generator)
open GiventalNovikovGraphAction (coeffAt coeffAt_project)
open SurfaceTarget (hirzebruchOne)

/-- The ruling appears at the same energy as 2E. -/
theorem window :
    generator hirzebruchOne 1 ∉ hirzebruchOne.effective.bounded 1 ∧
    (∀ d, generator hirzebruchOne d ∈ hirzebruchOne.effective.bounded 2) ∧
    ![2, 0] ∈ hirzebruchOne.effective.bounded 2 := by
  rw [← hirzebruchOne.bounded_eq, ← hirzebruchOne.bounded_eq]
  decide +kernel

/-- A full Novikov monomial in the actual energy-two quotient. -/
def q (β : hirzebruchOne.Curve) : GiventalNovikovEdge.Coefficients hirzebruchOne.effective ℚ 2 :=
  GiventalNovikovEdge.project hirzebruchOne.effective 2
    (NovikovSeries.monomial hirzebruchOne.effective β 1)

/-- Convolving the exceptional monomial with itself yields the full class 2E. -/
theorem exceptional_product : q ![1, 0] * q ![1, 0] = q ![2, 0] := by
  rw [q, ← map_mul, NovikovSeries.monomial_mul_monomial, one_mul,
    show (![1, 0] : hirzebruchOne.Curve) + ![1, 0] = ![2, 0] by decide]
  rfl

/-- The product survives in the quotient with its own nonzero coefficient. -/
theorem double_coefficient :
    coeffAt ⟨![2, 0], window.2.2⟩ (q ![1, 0] * q ![1, 0]) = 1 := by
  rw [exceptional_product, q, coeffAt_project]
  exact NovikovSeries.coeff_monomial_same _ _ _

/-- Neither generator projection picks up the product. -/
theorem double_projection (d : Fin 2) :
    GeneratorProjection.project hirzebruchOne ℚ d (window.2.1 d) (q ![1, 0] * q ![1, 0]) = 0 := by
  rw [exceptional_product, q, GeneratorProjection.project_mk]
  apply TrivSqZeroExt.ext
  · exact NovikovSeries.coeff_monomial_ne hirzebruchOne.effective
      (by decide : (0 : hirzebruchOne.Curve) ≠ ![2, 0]) 1
  · exact NovikovSeries.coeff_monomial_ne hirzebruchOne.effective
      (show generator hirzebruchOne d ≠ ![2, 0] by fin_cases d <;> decide) 1

/-- The ruling itself survives its projection with coefficient one. -/
theorem ruling_projection :
    GeneratorProjection.project hirzebruchOne ℚ 1 (window.2.1 1) (q ![0, 1]) = DualNumber.eps := by
  rw [q, GeneratorProjection.project_mk]
  apply TrivSqZeroExt.ext
  · exact NovikovSeries.coeff_monomial_ne hirzebruchOne.effective
      (by decide : (0 : hirzebruchOne.Curve) ≠ ![0, 1]) 1
  · rw [GeneratorProjection.snd_extract, show generator hirzebruchOne 1 = ![0, 1] by decide,
      NovikovSeries.coeff_monomial_same, DualNumber.snd_eps]

end AxiomaticGWTest.GKM.GeneratorProjection

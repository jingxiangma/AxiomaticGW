/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedClassicalWeights
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticGraphs
import AxiomaticGW.GKM.Fixtures.EllipticPairTopFactors

/-! # Quadratic part of the marked classical projector

The cubic and quadratic Bernoulli jets have identical factors wherever
a degree-two stratum uses them. The quadratic archive runs over all
seventeen isomorphism classes, including the vanishing κ₂ term.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedClassicalWeights

open EquivariantCoefficients EquivariantCalibrationReplay TensorProduct
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open PrimitiveCubicMarkedStrata (projector projector_mk)
open GenusTwoCotangentBaseChange (Comparison)
open GenusTwoClassicalQuadratic (stratumWeight weight decorations)
open GiventalGraphAction (Factors factors jet_bounds)
open ClassicalBernoulliLoop (certifiedJet)
open TautologicalStratum (mk boundedStrata)
open StrataModule (basis)

variable (X : SurfaceTarget) (i : Index X)

/-- The quadratic profile is the actual coefficient of the cubic jet
on strata of codimension at most two. -/
theorem quadratic_weight (x : TautologicalStratum 2 (Fin 1)) (hx : x.codimension ≤ 2) :
    projector X i x = stratumWeight ((request X).euler i) (diagonal X i) 1 x := by
  revert hx
  refine Quotient.inductionOn x ?_
  rintro ⟨G, hg⟩ hd
  change G.codimension ≤ 2 at hd
  have hv (v) := EllipticPairTopFactors.vertex_eq X i (G.graph.genus v)
    (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have hl := EllipticPairTopFactors.leg_eq X (G.legPsiPower 0)
    (((jet_bounds G).2.1 0).trans hd) i (Pi.single i 1)
  have he (e) := EllipticPairTopFactors.edge_eq X (G.halfEdgePsiPower e 0)
    (G.halfEdgePsiPower e 1) (by have := ((jet_bounds G).2.2 e).trans hd; omega) i i
  change projector X i (mk G hg) =
    weight ((request X).euler i) (diagonal X i) 1 (decorations G)
  rw [projector_mk X i G hg (by omega)]
  change algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹ *
    (factors (certifiedJet X 2)).colored G (fun _ ↦ i) (fun _ ↦ Pi.single i 1) = _
  rw [Factors.colored, Fin.prod_univ_one, hl, Pi.single_eq_same, map_inv₀, map_natCast, mul_comm]
  simp only [hv, he, if_true, weight, decorations, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, one_mul, div_eq_mul_inv]

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (B : Comparison PQ IQ P I) (Z : StrataRealization CQ 2 (Fin 1))
    (A : StrataRealization C 2 (Fin 1))
    (hA : ∀ x : TautologicalStratum 2 (Fin 1), x.codimension ≤ 3 →
      B.lift (1 ⊗ₜ[ℚ] Z.map (basis x)) = A.map (basis x))

include hA in
/-- Coefficient extension of the seventeen-column quadratic graph
yields the entire degree-two part of the marked projector class. -/
theorem quadratic :
    B.lift (GenusTwoClassicalQuadratic.graph X i Z.map (Pi.single i 1)) =
      ∑ x ∈ (boundedStrata (Fin 1) 2 2).filter (fun x ↦ x.codimension = 2),
        projector X i x • A.map (basis x) := by
  rw [← GenusTwoClassicalQuadratic.sum_over_strata, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hd := (Finset.mem_filter.mp hx).2.le
  rw [Pi.single_eq_same, lift_basis B Z A hA x (by omega), quadratic_weight X i x hd]

end AxiomaticGW.GKM.MarkedClassicalWeights

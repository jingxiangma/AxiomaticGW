/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoCotangentBaseChange
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedStrata
import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
import AxiomaticGW.GKM.Fixtures.EllipticPairTopFactors

/-! # Marked Bernoulli weights on the degree-zero genus-two graph columns

A projector fixes the color of the connected graph. Reading its remaining
factors in the original marked profiles retains the decorated automorphism
order. The coefficient extension is required only on the strata being tested.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedClassicalWeights

open EquivariantCoefficients EquivariantCalibrationReplay TensorProduct
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog)
open PrimitiveCubicMarkedStrata (projector projector_mk)
open GenusTwoCotangentBaseChange (Comparison)
open GiventalGraphAction (Factors jet_bounds)
open TautologicalStratum (mk boundedStrata)
open StrataModule (basis)

variable (X : SurfaceTarget) (i : Index X)

/-- The full one-marked jet agrees with the cubic profile on every
decorated graph through degree three, before imposing any relations. -/
theorem cubic_weight (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (hd : G.codimension ≤ 3) :
    projector X i (mk G hg) =
      GenusTwoClassicalCubic.weight ((request X).euler i) (diagonal X i) (cubicLog X i) 1
        (GenusTwoClassicalCubic.profile G) := by
  have hv (v) := UnmarkedGenusTwoFactors.vertex_eq X i (G.graph.genus v)
    (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have hl := PrimitiveCubicClassicalLeg.leg_eq X (G.legPsiPower 0)
    (((jet_bounds G).2.1 0).trans hd) i (Pi.single i 1)
  have he (e) := UnmarkedGenusTwoFactors.edge_eq X (G.halfEdgePsiPower e 0)
    (G.halfEdgePsiPower e 1) (by have := ((jet_bounds G).2.2 e).trans hd; omega) i i
  rw [projector_mk X i G hg hd, PrimitiveCubicOneMark.base, Factors.colored, Fin.prod_univ_one,
    hl, Pi.single_eq_same, mul_one, map_inv₀, map_natCast, mul_comm]
  simp only [hv, he, if_true, GenusTwoClassicalCubic.weight, GenusTwoClassicalCubic.profile,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply, one_mul, div_eq_mul_inv]

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (B : Comparison PQ IQ P I) (Z : StrataRealization CQ 2 (Fin 1))
    (A : StrataRealization C 2 (Fin 1))
    (hA : ∀ x : TautologicalStratum 2 (Fin 1), x.codimension ≤ 3 →
      B.lift (1 ⊗ₜ[ℚ] Z.map (basis x)) = A.map (basis x))

include hA

/-- Compatibility on a rational basis stratum implies compatibility
on every scalar multiple after extension to the character field. -/
theorem lift_basis (x : TautologicalStratum 2 (Fin 1)) (hx : x.codimension ≤ 3)
    (c : Coefficient) :
    B.lift (c ⊗ₜ[ℚ] Z.map (basis x)) = c • A.map (basis x) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  rw [← hA x hx, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

open GenusTwoClassicalCubicRows (columns)

/-- The original 49 cubic columns have exactly the marked projector weights. -/
theorem cubic (hdegree : ∀ j, (columns j).codimension = 3) :
    B.lift (GenusTwoClassicalCubic.graph X i Z.map (Pi.single i 1)) =
      ∑ j, projector X i (columns j) • A.map (basis (columns j)) := by
  rw [GenusTwoClassicalCubic.graph, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd := (hdegree j).le
  rw [← GenusTwoClassicalCubic.columns_eq] at hd ⊢
  rw [lift_basis B Z A hA _ hd, cubic_weight X i _ _ hd, Pi.single_eq_same]

end AxiomaticGW.GKM.MarkedClassicalWeights

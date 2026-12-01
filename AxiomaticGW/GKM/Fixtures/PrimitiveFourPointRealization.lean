/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointDivisor
public import AxiomaticGW.Tautological.WDVVRealization
public import AxiomaticGW.Tautological.LowGenus

/-! # Cohomology realization of the primitive four-point graph expression

The forgetful and separating pushforwards supply the kappa and three boundary classes.
The ordinary genus-zero point formula gives their degrees and those of the four marked
cotangent lines. The result concerns the specified graph action on the projector theory.
Identifying a surface's full stable-map CohFT requires its geometric comparison.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open EquivariantCoefficients PointTarget
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
variable (P : PsiClasses C) (F : ForgetfulPushforward C I) (N : SeparatingPushforward C I)

/-- Operation on stable-curve cohomology for each labelled PPZ graph column. -/
def columnClass : Fin 8 → C.H 0 (Fin 4) :=
  let psi := P.psi 0 (Fin 4) WDVV.stableArity
  ![P.kappa F 0 (Fin 4) WDVV.stableArity 1, psi 0, psi 1, psi 2, psi 3,
    WDVV.boundaryClass N 0, WDVV.boundaryClass N 1, WDVV.boundaryClass N 2]

private theorem single_integral (G : GenusZeroPsiFormula P I)
    (n : ℕ) (h : StableArity 0 (Fin n)) (i : Fin n) (m : ℕ)
    (hm : genusZeroPsiValue n (Pi.single i m) = 1) :
    I.integrate 0 (Fin n) h ((P.psi 0 (Fin n) h i)^m) = 1 := by
  have hg := G.formula n h (Pi.single i m)
  simpa only [intersectionNumber_of_stable P I 0 (Fin n) h, P.monomial_single h,
    hm, map_one] using hg

/-- The kappa degree comes from the fifth marking's squared cotangent line, each leg
from the four-point psi integral, and each boundary from two three-point volumes. -/
theorem column_integral (G : GenusZeroPsiFormula P I) (k : Fin 8) :
    I.integrate 0 (Fin 4) WDVV.stableArity (columnClass P F N k) = 1 := by
  have h4 (i : Fin 4) : I.integrate 0 (Fin 4) WDVV.stableArity
      (P.psi 0 (Fin 4) WDVV.stableArity i) = 1 := by
    simpa only [pow_one] using single_integral P G 4 WDVV.stableArity i 1
      ((by decide +kernel : ∀ j : Fin 4, genusZeroPsiValue 4 (Pi.single j 1) = 1) i)
  have h5 : StableArity 0 (Fin 5) := by norm_num [StableArity]
  have hnew : I.integrate 0 (Option (Fin 4)) WDVV.stableArity.option
      ((P.psi 0 _ WDVV.stableArity.option none)^2) = 1 := by
    have h := I.integrate_rename 0 (Fin 5) (Option (Fin 4)) h5 WDVV.stableArity.option
      (finSuccEquiv 4) ((P.psi 0 _ h5 0)^2)
    rw [map_pow, P.rename_psi, finSuccEquiv_zero] at h
    exact h.trans (single_integral P G 5 h5 0 2 (by decide +kernel))
  have h3 : I.integrate 0 (Option (Fin 2)) StableArity.zero_option_fin_two 1 = 1 := by
    have h := I.integrate_rename 0 (Fin 3) (Option (Fin 2)) StableArity.zero_fin_three
      StableArity.zero_option_fin_two (finSuccEquiv 2) 1
    rw [map_one] at h
    have hg := G.formula 3 StableArity.zero_fin_three (fun _ ↦ 0)
    simpa only [h, intersectionNumber_of_stable P I 0 (Fin 3) StableArity.zero_fin_three,
      PsiClasses.monomial_zero, genusZeroPsiValue_zero_three, map_one] using hg
  have hnode (i : Fin 3) : I.integrate 0 (Fin 4) WDVV.stableArity
      (WDVV.boundaryClass N i) = 1 := by
    rw [WDVV.boundaryClass, I.integrate_rename, N.integrate_push 0 0 (Fin 2) (Fin 2),
      StableCurveIntegration.tensorIntegral_tmul, h3, one_mul]
  fin_cases k
  · change I.integrate _ _ _ (F.push _ _ _ _) = 1
    rw [F.integrate_push]
    exact hnew
  all_goals first | exact h4 _ | exact hnode _

variable (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
variable (v : Fin 4 → Index X → Coefficient)

/-- The codimension-one correction in the cohomology of the labelled four-point space. -/
def classValue : C.H 0 (Fin 4) :=
  ∑ k, weight X d u v k • columnClass P F N k

/-- Integrating the actual pushforwards and cotangent classes yields the degree of the
eight-term formal expression. -/
theorem integrate_classValue (G : GenusZeroPsiFormula P I) :
    I.integrate 0 (Fin 4) WDVV.stableArity (classValue P F N X d u v) = degree X d u v := by
  simp only [classValue, map_sum, map_smul, column_integral P F N G, smul_eq_mul,
    mul_one, degree, expression, Finsupp.linearCombination_single]

/-- Integrating the eight geometric columns with an anticanonical marking recovers
the held native three-point tensor times the full curve degree. -/
theorem integrate_anticanonical_basis (G : GenusZeroPsiFormula P I) (i j k : Index X) :
    let r := EquivariantCalibrationReplay.request X
    I.integrate 0 (Fin 4) WDVV.stableArity
      (classValue P F N X d u ![r.tangentSum, r.restrictions.col i, r.restrictions.col j,
        r.restrictions.col k]) = (EquivariantCalibrationReplay.energy X d : Coefficient) *
          SmallQuantumGeneratorComparison.tensor x y X d i j k := by
  dsimp only
  rw [integrate_classValue P F N _ _ _ _ G, anticanonical_basis_degree]

attribute [local instance] strataRealizationModule

/-- A realization respecting the primitive marking, forgetful and gluing operations
takes the actual eight-term formal graph expression to its cohomology class. -/
theorem realize_expression (W : StrataRealization C 0 (Fin 4))
    (B : StrataRealization C 0 (Option (Fin 4)))
    (A : StrataRealization C 0 (Option (Fin 2))) (U : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hpsi : W.LegPsiCompatible P WDVV.stableArity)
    (hw : W.map (StrataModule.basis (TautologicalStratum.fundamental _ _ WDVV.stableArity)) = 1)
    (hkappa : W.KappaForgetfulCompatible B F WDVV.stableArity 1)
    (hnew : B.LegPsiCompatible P WDVV.stableArity.option)
    (hb : B.map (StrataModule.basis (TautologicalStratum.fundamental _ _
      WDVV.stableArity.option)) = 1)
    (hsep : A.SeparatingCompatible A U N StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two)
    (ha : A.map (StrataModule.basis (TautologicalStratum.fundamental _ _
      StableArity.zero_option_fin_two)) = 1)
    (hlabel : ∀ i, U.RelabelCompatible W (StableArity.separating StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two) WDVV.stableArity (WDVV.labels i)) :
    Finsupp.linearCombination Coefficient (fun s ↦ W.map (StrataModule.basis s))
      (expression X d u v) = classValue P F N X d u v := by
  have hleg (n : Fin 4) :
      W.map (StrataModule.basis (TautologicalStratum.oneVertex _ _ WDVV.stableArity 0
        (Pi.single n 1))) = P.psi _ _ WDVV.stableArity n := by
    have h := W.map_addLegPsi_single P WDVV.stableArity hpsi
      (TautologicalStratum.fundamental _ _ WDVV.stableArity) n 1
    rw [hw, one_mul, pow_one] at h
    simpa only [TautologicalStratum.fundamental, TautologicalStratum.addLegPsi_oneVertex,
      ← Pi.zero_def, zero_add] using h
  have hc (k : Fin 8) : W.map (StrataModule.basis (strata k)) = columnClass P F N k := by
    fin_cases k
    · exact W.map_kappaGenerator B F P _ 1 hkappa hnew hb
    all_goals first | exact hleg _ | exact WDVV.map_column A U W N hsep ha hlabel _
  simp only [expression, map_sum, Finsupp.linearCombination_single, hc, classValue]

end
end AxiomaticGW.GKM.PrimitiveFourPoint

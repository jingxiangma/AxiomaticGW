/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinementCut

/-! # The geometric pullback of a marked nested rational divisor -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement
open GiventalRefinementSeparatingRealization GiventalRefinementPacket GiventalNodeFactorization
open GiventalRationalTailRestriction GiventalRationalTailNested PsiBoundaryExpansion
open scoped TensorProduct
variable {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U] {g : ℕ}
variable (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
variable [Nonempty X]

/-- The marking set of the original inner tail identifies the second boundary factor. -/
def rightOld : U ≃ Mark (innerBoundary m k e) (right (innerBoundary m k e)) where
  toFun u := ⟨.inr u, rfl⟩
  invFun s := match s with
    | ⟨.inl _, bad⟩ => (Fin.zero_ne_one bad).elim
    | ⟨.inr u, _⟩ => u
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | u, h⟩
    · exact (Fin.zero_ne_one h).elim
    · rfl

private theorem splitLabels :
    (labels (innerBoundary m k e) (pathSplit m k e)).symm =
      (leftOld m k e).sumCongr (rightOld m k e) := by
  ext s
  apply (labels (innerBoundary m k e) (pathSplit m k e)).injective
  rw [Equiv.apply_symm_apply]
  cases s <;> rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I}
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)

/-- Identify the genus of the ordered separating graph with the geometric genus of
the nested family, on the original ambient marking set. -/
def ambientGenus : C.H (innerBoundary m k e).graph.totalGenus (S ⊕ U) ≃ₐ[K] C.H g (S ⊕ U) :=
  EvenGradedAlgebra.congr (congrArg (fun j ↦ C.H j (S ⊕ U))
    (genus_sum (innerBoundary m k e) (pathSplit m k e)).symm)

/-- For the actual two nested divisors the finite common-refinement calculation,
after cutting and realization, agrees with the geometric pullback. The component
realizations use only the primitive laws for the displayed bridge and fundamental class. -/
theorem geometricPullback_eq_realize [Nonempty M] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Q : PsiForgetFormula P) (hQ : TailCompatible Q F N)
    (H : TailForgetCompatible C)
    (hl : ((bridge m (middleStable X)).relabel
      ((rightLabels e).trans (leftOld m k e).optionCongr)).Compatible Z F N)
    (hr : let A := innerBoundary m k e
      (GluingExpression.fundamental _ _ (factor_stable A (pathSplit m k e)
        (Equiv.swap 0 1 A.first))).Compatible Z F N) :
    let A := innerBoundary m k e
    let sep := pathSplit m k e
    let D := divisor F m (outerStable k X) (ambientLabels e U)
    geometricPullback A C sep ((ambientGenus (C := C) m k e).symm D) =
      realize A (Z _ _) (Z _ _) sep
        (extend K (rawBasis (TautologicalStratum.mk (outerDivisor m k e) rfl) A)) := by
  dsimp only
  let A := innerBoundary m k e
  let sep := pathSplit m k e
  let D := divisor F m (outerStable k X) (ambientLabels e U)
  let main := (StableArity.equiv (rightLabels e)).mp (m.separating (middleStable X))
  let l := leftOld m k e
  let r := rightOld m k e
  let sl := factor_stable A sep A.first
  let sr := factor_stable A sep (Equiv.swap 0 1 A.first)
  let q := (rightLabels e).trans l.optionCongr
  have nat := DFunLike.congr_fun (C.separating_natural g 0 S U _ _ main k sl sr l r) D
  change Algebra.TensorProduct.map _ _ (C.separating g 0 S U main k D) =
    C.separating g 0 _ _ sl sr (C.rename g _ _ _ _ (l.sumCongr r) D) at nat
  rw [subtail_right F B P Q hQ H m k e, Algebra.TensorProduct.map_tmul] at nat
  simp only [AlgEquiv.toAlgHom_apply, map_one, rename_divisor] at nat
  have bridgeClass := GluingExpression.map_stratum_eq_classValue Z F N
    ((bridge m (middleStable X)).relabel q) hl
  change (Z _ _).map _ = divisor F m (middleStable X) q at bridgeClass
  rw [realize_rationalSubtail m k e (Z _ _) (Z _ _)]
  change _ = (Z g _).map (StrataModule.basis
    (((bridge m (middleStable X)).relabel q).stratum)) ⊗ₜ[K]
    (Z 0 _).map (StrataModule.basis (TautologicalStratum.fundamental 0 _ sr))
  change (Z 0 _).map (StrataModule.basis (TautologicalStratum.fundamental 0 _ sr)) = 1 at hr
  rw [bridgeClass, hr]
  change C.separating g 0 _ _ sl sr (C.rename g _ _ _ _ (labels A sep).symm
    ((ambientGenus (C := C) m k e) ((ambientGenus (C := C) m k e).symm D))) = _
  rw [AlgEquiv.apply_symm_apply, splitLabels]
  exact nat.symm

/-- Compare both sides on the submitted raw stratum basis vector itself. Primitive
realization compatibility for the input bridge identifies it with the outer divisor. -/
theorem pullback_basis_eq_realize [Nonempty M] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (Q : PsiForgetFormula P) (hQ : TailCompatible Q F N)
    (H : TailForgetCompatible C)
    (hi : ((bridge m (outerStable k X)).relabel (ambientLabels e U)).Compatible Z F N)
    (hl : ((bridge m (middleStable X)).relabel
      ((rightLabels e).trans (leftOld m k e).optionCongr)).Compatible Z F N)
    (hr : let A := innerBoundary m k e
      (GluingExpression.fundamental _ _ (factor_stable A (pathSplit m k e)
        (Equiv.swap 0 1 A.first))).Compatible Z F N) :
    let A := innerBoundary m k e
    let sep := pathSplit m k e
    let x := TautologicalStratum.mk (outerDivisor m k e) rfl
    geometricPullback A C sep ((Z _ _).map (StrataModule.basis x)) =
      realize A (Z _ _) (Z _ _) sep (extend K (rawBasis x A)) := by
  dsimp only
  rw [← geometricPullback_eq_realize m k e F Z B P Q hQ H hl hr]
  apply congrArg
  apply (ambientGenus (C := C) m k e).injective
  rw [AlgEquiv.apply_symm_apply]
  let D := outerDivisor m k e
  have cast {a b : ℕ} (h : a = b) (ha : D.graph.totalGenus = a) :
      EvenGradedAlgebra.congr (congrArg (fun j ↦ C.H j (S ⊕ U)) h)
        ((Z a _).map (StrataModule.basis (TautologicalStratum.mk D ha))) =
        (Z b _).map (StrataModule.basis (TautologicalStratum.mk D (ha.trans h))) := by
    subst b
    rfl
  exact (cast (b := g) (genus_sum (innerBoundary m k e) (pathSplit m k e)).symm rfl).trans
    (GluingExpression.map_stratum_eq_classValue Z F N
      ((bridge m (outerStable k X)).relabel (ambientLabels e U)) hi)

end AxiomaticGW.GKM.GiventalNestedRefinement

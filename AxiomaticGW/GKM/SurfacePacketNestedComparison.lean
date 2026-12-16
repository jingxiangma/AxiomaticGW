/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundaryComparison
public import AxiomaticGW.GKM.GiventalNestedRefinementGeometry

/-! # The weighted surface discrepancy after removing an enclosing rational divisor

The nested comparison identifies the geometric and reconstructed pullbacks of the
enclosing divisor. Its contribution to the discrepancy therefore vanishes at each
retained curve class, independently of the value of its packet coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalRefinementPacket GiventalRefinementSeparatingRealization GiventalNestedRefinement
open GiventalNodeFactorization GiventalRationalTailRestriction GiventalRationalTailNested
open PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {metric v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E metric P Q η u)
    (c : GiventalNovikovJet.Certified D E n metric v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U] [Nonempty M] [Nonempty X]
    {g : ℕ} {C : StableCurveCohomology K}

open Classical in
/-- At arbitrary packet order, erase the enclosing rational divisor from the weighted
discrepancy along its inner subtail. Every remaining stratum retains its full coefficient. -/
theorem surface_nested_rational_discrepancy (m : StableArity g (Option M))
    (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S) (a : S ⊕ U → ι → NovikovSeries D K)
    {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I}
    (G : GluingForgetfulCompatibility F N) (ψ : PsiClasses C) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    (hi : ((bridge m (outerStable k X)).relabel (ambientLabels e U)).Compatible Z F N)
    (hl : ((bridge m (middleStable X)).relabel
      ((rightLabels e).trans (leftOld m k e).optionCongr)).Compatible Z F N)
    (hr : let B := innerBoundary m k e
      (GluingExpression.fundamental _ _ (factor_stable B (pathSplit m k e)
        (Equiv.swap 0 1 B.first))).Compatible Z F N) :
    let B := innerBoundary m k e
    let h := pathSplit m k e
    let x := TautologicalStratum.mk (outerDivisor m k e) rfl
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B (Z _ _) (Z _ _) h
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ y ∈ (frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a).erase x,
        frame.surfaceTermWeight c β hβ y a •
          (geometricPullback B C h ((Z _ _).map (StrataModule.basis y)) -
            L (extend K (rawBasis y B))) := by
  dsimp only
  rw [frame.surface_separating_discrepancy c β hβ _ (pathSplit m k e) (Z _ _) (Z _ _) (Z _ _) a]
  apply (Finset.sum_erase _ _).symm
  let x := TautologicalStratum.mk (outerDivisor m k e) rfl
  let weight := frame.surfaceTermWeight c β hβ x a
  exact (congrArg (fun z : Target (innerBoundary m k e) C ↦ weight • z)
    (sub_eq_zero.mpr (pullback_basis_eq_realize m k e F Z G ψ Kψ hK H hi hl hr))).trans
    (smul_zero weight)

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

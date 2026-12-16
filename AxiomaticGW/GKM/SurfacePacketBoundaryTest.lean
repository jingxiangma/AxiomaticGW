/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketRationalComparison
public import AxiomaticGW.CohFT.TensorDegreeProduct

/-! # Testing a packet restriction in complementary degree

The geometric and common-refinement restrictions are homogeneous on each
source stratum. Multiplication by a homogeneous class on the normalization
therefore bounds the codimension of the nodal comparisons needed in a packet.
The cutoff depends on the test and applies to packets of arbitrary order. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementSeparatingRealization
open GiventalCorollaSeparatingRealization PsiBoundaryExpansion

open Classical in
private theorem sum_mul_cutoff {X K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (t : Finset X) (deg : X → ℕ) (q d : ℕ) (w : X → K) (f : X → A) (z : A)
    (kill : ∀ x, d < deg x + q → f x * z = 0) :
    (∑ x ∈ t, w x • f x) * z =
      ∑ x ∈ t with deg x + q ≤ d, w x • (f x * z) := by
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc]
  symm
  apply Finset.sum_filter_of_ne
  intro x _ h
  by_contra! high
  exact h (by rw [kill x high, smul_zero])

variable {S : Type} [Fintype S]
variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {metric v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E metric P Q η u)
    (c : GiventalNovikovJet.Certified D E n metric v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {C : StableCurveCohomology K}

variable (B : OrderedBoundary S) (h : left B ≠ right B)
    (a : S → ι → NovikovSeries D K) {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (G : GluingForgetfulCompatibility F N) (Sq : ForgetfulSquareCompatibility U F)
    (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (J : ForgetfulSeparatingComposition U F)
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (hc : ∀ j (V : Type) [Fintype V] (s : StableArity j V),
      (Z j V).CorollaForgetfulCompatible (Z j (Option V)) U s)
    (hp : ∀ j (V : Type) [Fintype V] (s : StableArity j V), (Z j V).LegPsiCompatible ψ s)
    (h₁ : ∀ j (V : Type) [Fintype V] (s : StableArity j V),
      (Z j V).map (StrataModule.basis (TautologicalStratum.fundamental j V s)) = 1)
    (hr : ∀ {j} {V W : Type} [Fintype V] [Fintype W] (s : StableArity j V)
      (t : StableArity j W) (e : V ≃ W), (Z j V).RelabelCompatible (Z j W) s t e)
    (hs : ∀ {j k} {V W : Type} [Fintype V] [Fintype W] (s : StableArity j (Option V))
      (t : StableArity k (Option W)),
      (Z j (Option V)).SeparatingCompatible (Z k (Option W)) (Z (j + k) (V ⊕ W)) F s t)
    (dual : Function.Injective (fun y : Target B C ↦ fun z ↦
      I.tensorIntegral _ _ _ _ (firstStable B h) (secondStable B h) (y * z)))

include U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual in
open Classical in
/-- After testing the separating restriction, smooth, crossed and coincident
rational comparisons are already certified. Every other nodal comparison is
needed only through the dimension remaining after multiplication by the test. -/
theorem surface_separating_test_residual {q : ℕ} (z : Target B C)
    (hz : z ∈ tensorDegree (C.H _ (Option (Mark B (left B))))
      (C.H _ (Option (Mark B (right B)))) q) :
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B (Z _ _) (Z _ _) h
    let remaining := ((frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a).filter
      (fun x ↦ 0 < x.edgeCount)).filter (fun x ↦ ¬ ComparedRationalInput B x)
    (geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B)) * z =
      ∑ x ∈ remaining with x.codimension + q ≤ d, frame.surfaceTermWeight c β hβ x a •
        ((geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) -
          L (extend K (rawBasis x B))) * z) := by
  dsimp only
  rw [frame.surface_separating_residual c β hβ B h a U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual]
  apply sum_mul_cutoff
  intro x hx
  exact GiventalDimensionOneSewing.tensor_zero_above_dimensions (firstStable B h) (secondStable B h)
    hx (mul_mem_tensorDegree _ _ (Submodule.sub_mem _
      (geometricPullback_degree B h ((Z _ _).map_basis_degree x))
      (realize_rawBasis_degree B (Z _ _) (Z _ _) h x)) hz)

include U F N ψ G Sq Kψ hK H J Z hc hp h₁ hr hs dual in
/-- Testing one degree below the top requires coverage only for nodal divisors.
The hypothesis is a finite graph classification at the submitted curve weight. -/
theorem surface_separating_test_of_divisor_cover {q : ℕ} (z : Target B C)
    (hz : z ∈ tensorDegree (C.H _ (Option (Mark B (left B))))
      (C.H _ (Option (Mark B (right B)))) q)
    (hd : StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B))) ≤ q + 1)
    (cover : ∀ x ∈ frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus 1 a,
      0 < x.edgeCount → ComparedRationalInput B x) :
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) * z =
      realize B (Z _ _) (Z _ _) h
        (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) * z := by
  classical
  apply sub_eq_zero.mp
  rw [← sub_mul, frame.surface_separating_test_residual c β hβ B h a U F N ψ G Sq Kψ hK H J
    Z hc hp h₁ hr hs dual z hz]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hrat, hdeg⟩ := Finset.mem_filter.mp hx
  obtain ⟨hn, excluded⟩ := Finset.mem_filter.mp hrat
  obtain ⟨member, edge⟩ := Finset.mem_filter.mp hn
  obtain ⟨order, _, weight⟩ := (frame.mem_surfaceBoundaryInputs c β hβ a x).mp member
  exact (excluded (cover x ((frame.mem_surfaceBoundaryInputs c β hβ a x).mpr
    ⟨order, by omega, weight⟩) edge)).elim

include U ψ N Sq Kψ hK H G hc hp h₁ in
open Classical GiventalRefinementHandleRealization in
/-- For an ordered handle, the corresponding tested discrepancy retains just
the weighted nodal inputs through the complementary codimension. -/
theorem surface_handle_test_residual {g q : ℕ} (Jₙ : ForgetfulNonseparatingComposition U N)
    (s : StableArity (g + 1) S) (z : C.H g (Option (Option S)))
    (hz : z ∈ (C.H g (Option (Option S))).degree q)
    (hd : Function.Injective (fun y : C.H g (Option (Option S)) ↦
      fun t ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (y * t))) :
    let Bₙ := OrderedBoundary.handle s
    let L := GiventalRefinementHandleRealization.realize (Z g (Option (Option S)))
    let d := StableArity.dimension g (Option (Option S))
    let nodal := (frame.surfaceBoundaryInputs c β hβ (g + 1) d a).filter (fun x ↦ 0 < x.edgeCount)
    (C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ (g + 1) a Bₙ)) * z =
      ∑ x ∈ nodal with x.codimension + q ≤ d, frame.surfaceTermWeight c β hβ x a •
        ((C.nonseparating g S s ((Z _ _).map (StrataModule.basis x)) -
          L (extend K (rawBasis x Bₙ))) * z) := by
  dsimp only
  rw [frame.surface_handle_nodal_discrepancy c β hβ U ψ N Sq Kψ hK H G Z hc hp h₁ Jₙ s a hd]
  apply sum_mul_cutoff
  intro x hx
  exact C.eq_zero_of_dimension_lt _ _ (StableArity.double_option_iff.mpr s) _ _
    (SetLike.mul_mem_graded (Submodule.sub_mem _
      (C.nonseparating_degree _ _ s _ _ ((Z _ _).map_basis_degree x))
      (GiventalRefinementHandleRealization.realize_rawBasis_degree (Z _ _) x _)) hz) hx

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

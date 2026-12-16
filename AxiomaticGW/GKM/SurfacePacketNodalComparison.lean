/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundaryComparison
public import AxiomaticGW.GKM.GiventalCorollaHandleRealization
public import AxiomaticGW.GKM.GiventalCorollaSeparatingRealization
public import AxiomaticGW.GKM.GiventalDivisorStrata

/-! # Nodal sources in a submitted packet's boundary comparison

The smooth-source discrepancy vanishes on each of its raw positive kappa and
labelled cotangent monomials. Only input strata with at least one internal edge
remain. In order zero the unique undecorated input yields the fundamental class
on the normalization, using its raw coefficient once. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementPacket
open GiventalRefinementTerms GiventalRefinementDecoration GiventalCorollaMultiplicity
open GiventalRefinementGeometricComparison GiventalDivisorStrata PsiBoundaryExpansion
open scoped TensorProduct

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {C : StableCurveCohomology K} {g : ℕ} {S : Type} [Fintype S]

private theorem extend_fundamental (B : OrderedBoundary S) (s : StableArity g S)
    (hg : B.graph.totalGenus = g) :
    extend K (rawBasis (TautologicalStratum.fundamental g S s) B) =
      Finsupp.single (term (bare B.graph) (B.edge, B.first) 0) 1 := by
  classical
  let m := canonical B s 0 0
  have hp : polynomial m (smoothFibre m) = 1 := by
    rw [polynomial, smooth_transfer]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, Finsupp.prod_zero_index, mul_one]
  have ho : order (TautologicalStratum.oneVertex g S s 0 0) = 1 :=
    GiventalGraphAction.Factors.decoratedCorolla_automorphismCount g s 0 0
  change extend K (rawBasis (TautologicalStratum.oneVertex g S s 0 0) B) = _
  rw [rawBasis, ho, Nat.cast_one, one_smul,
    smooth_expansion B s 0 0 hg]
  change extend K (∑ u ∈ (polynomial m (smoothFibre m)).support,
    Finsupp.single (term (bare B.graph) (B.edge, B.first) u)
      ((polynomial m (smoothFibre m)).coeff u)) = _
  rw [hp, MvPolynomial.support_one, Finset.sum_singleton]
  simp only [MvPolynomial.coeff_zero_one, extend, Finsupp.mapRange_single, map_one]

private theorem eq_fundamental_of_input (s : StableArity g S) (d : ℕ)
    (a : S → ι → NovikovSeries D K) (x : TautologicalStratum g S)
    (hx : x ∈ frame.surfaceBoundaryInputs c β hβ g d a) (hzero : min n d = 0) :
    x = TautologicalStratum.fundamental g S s := by
  obtain ⟨hn, hd, _⟩ := (frame.mem_surfaceBoundaryInputs c β hβ a x).mp hx
  exact GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero s x
    ((le_min hn hd).trans hzero.le)

open GiventalRefinementHandleRealization GiventalCorollaHandleRealization in
/-- When the order or normalization dimension is zero, the complete handle
comparison needs just the two fundamental-class realizations. -/
theorem surface_handle_zero_order (s : StableArity (g + 1) S)
    (Y : StrataRealization C (g + 1) S) (Z : StrataRealization C g (Option (Option S)))
    (a : S → ι → NovikovSeries D K)
    (hY : Y.map (StrataModule.basis (TautologicalStratum.fundamental (g + 1) S s)) = 1)
    (hZ : Z.map (StrataModule.basis (TautologicalStratum.fundamental g _
      (StableArity.double_option_iff.mpr s))) = 1)
    (hzero : min n (StableArity.dimension g (Option (Option S))) = 0) :
    C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) Y a) =
      realize Z (frame.surfaceBoundaryCurve c β hβ (g + 1) a (OrderedBoundary.handle s)) := by
  classical
  apply sub_eq_zero.mp
  rw [frame.surface_handle_discrepancy c β hβ s Y Z a]
  apply Finset.sum_eq_zero
  intro x hx
  rw [eq_fundamental_of_input frame c β hβ s _ a x hx hzero, hY, map_one,
    extend_fundamental (OrderedBoundary.handle s) s
      (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).graph_totalGenus,
    realize_single, cut_term, Option.elim_some, one_smul]
  have hp : cutPowers s 0 = 0 := by funext m; rcases m with _ | (_ | j) <;> rfl
  have hk : (decorate (graph s) 0).kappaPower (0 : Fin 1) = 0 := by ext; rfl
  change Z.map (StrataModule.basis (TautologicalStratum.oneVertex g _
    (StableArity.double_option_iff.mpr s) 0 0)) = 1 at hZ
  rw [hp, hk, hZ, sub_self, smul_zero]

open GiventalRefinementSeparatingRealization GiventalCorollaSeparatingRealization in
private theorem undecorated_component (B : OrderedBoundary S) (h : left B ≠ right B) (b : Fin 2) :
    let f := decorationContraction B 0
    component B f (partition B f h) b (w := B.graph.endpoint B.edge b) rfl =
      TautologicalStratum.fundamental _ _ (factor_stable B h b) := by
  dsimp only
  rw [component_oneVertex]
  apply congrArg₂ (TautologicalStratum.oneVertex _ _ _)
  · ext; rfl
  · funext j; cases j <;> rfl

open GiventalRefinementSeparatingRealization GiventalCorollaSeparatingRealization in
/-- The order-zero separating calculation uses the fundamental class on each
of the ordered factors. It also covers a normalization of dimension zero. -/
theorem surface_separating_zero_order (B : OrderedBoundary S) (h : left B ≠ right B)
    (s : StableArity B.graph.totalGenus S) (Y : StrataRealization C B.graph.totalGenus S)
    (ZL : StrataRealization C _ (Option (Mark B (left B))))
    (ZR : StrataRealization C _ (Option (Mark B (right B)))) (a : S → ι → NovikovSeries D K)
    (hY : Y.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (hL : ZL.map (StrataModule.basis (TautologicalStratum.fundamental _ _ (firstStable B h))) = 1)
    (hR : ZR.map (StrataModule.basis (TautologicalStratum.fundamental _ _ (secondStable B h))) = 1)
    (hzero : min n (StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))) = 0) :
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus Y a) =
      realize B ZL ZR h (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) := by
  classical
  apply sub_eq_zero.mp
  rw [frame.surface_separating_discrepancy c β hβ B h Y ZL ZR a]
  apply Finset.sum_eq_zero
  intro x hx
  rw [eq_fundamental_of_input frame c β hβ s _ a x hx hzero, hY, map_one,
    extend_fundamental B s rfl]
  let f := decorationContraction B 0
  have hval : realize B ZL ZR h (Finsupp.single (term (bare B.graph) (B.edge, B.first) 0) 1) =
      1 := by
    rw [show term (bare B.graph) (B.edge, B.first) 0 =
      Quotient.mk _ ⟨decorate (bare B.graph) 0, (B.edge, B.first)⟩ from rfl,
      realize_single B _ _ h f, one_smul]
    change ZL.map (StrataModule.basis (component B f (partition B f h) B.first rfl)) ⊗ₜ[K]
      ZR.map (StrataModule.basis (component B f (partition B f h) (Equiv.swap 0 1 B.first) rfl)) = 1
    erw [undecorated_component B h B.first, undecorated_component B h (Equiv.swap 0 1 B.first)]
    rw [hL, hR]
    rfl
  rw [hval, sub_self, smul_zero]

variable {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (ψ : PsiClasses C)
    {F : SeparatingPushforward C I} (N : NonseparatingPushforward C I)
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (Z : (l : ℕ) → (V : Type) → [Fintype V] → StrataRealization C l V)
    (hc : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).CorollaForgetfulCompatible (Z l (Option V)) U s)
    (hp : ∀ l (V : Type) [Fintype V] (s : StableArity l V), (Z l V).LegPsiCompatible ψ s)
    (h₁ : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).map (StrataModule.basis (TautologicalStratum.fundamental l V s)) = 1)

open GiventalRefinementHandleRealization in
open Classical in
include U ψ N Sq Kψ hK H G hc hp h₁ in
/-- All smooth inputs cancel at arbitrary order on the ordered handle. -/
theorem surface_handle_nodal_discrepancy (J : ForgetfulNonseparatingComposition U N)
    (s : StableArity (g + 1) S) (a : S → ι → NovikovSeries D K)
    (dual : Function.Injective (fun y : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (y * z))) :
    let B := OrderedBoundary.handle s
    let L := realize (Z g (Option (Option S)))
    let d := StableArity.dimension g (Option (Option S))
    C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ (g + 1) a B) =
      ∑ x ∈ frame.surfaceBoundaryInputs c β hβ (g + 1) d a with 0 < x.edgeCount,
        frame.surfaceTermWeight c β hβ x a •
          (C.nonseparating g S s ((Z _ _).map (StrataModule.basis x)) -
            L (extend K (rawBasis x B))) := by
  dsimp only
  rw [frame.surface_handle_discrepancy c β hβ s (Z _ _) (Z _ _) a]
  apply sum_nodal s
  intro κ d
  rw [GiventalCorollaHandleRealization.pullback_eq_realize U ψ N Sq Kψ hK H
    (Z g) (hc g) (hp g) (h₁ g) (Z (g + 1)) (hc _) (hp _) (h₁ _) G J s κ d dual,
    sub_self, smul_zero]

open GiventalRefinementSeparatingRealization GiventalCorollaSeparatingRealization in
open Classical in
include U ψ N Sq Kψ hK H G hc hp h₁ in
/-- Only nodal inputs contribute to the discrepancy on an arbitrary labelled
separating boundary. Its two tensors retain their ordered components. -/
theorem surface_separating_nodal_discrepancy (J : ForgetfulSeparatingComposition U F)
    (B : OrderedBoundary S) (h : left B ≠ right B) (a : S → ι → NovikovSeries D K)
    (dual : Function.Injective (fun y : Target B C ↦ fun z ↦
      I.tensorIntegral _ _ _ _ (firstStable B h) (secondStable B h) (y * z))) :
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B (Z _ _) (Z _ _) h
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus (Z _ _) a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ x ∈ frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a with 0 < x.edgeCount,
        frame.surfaceTermWeight c β hβ x a •
          (geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) -
            L (extend K (rawBasis x B))) := by
  dsimp only
  rw [frame.surface_separating_discrepancy c β hβ B h (Z _ _) (Z _ _) (Z _ _) a]
  have s : StableArity B.graph.totalGenus S := (genus_sum B h) ▸
    (StableArity.equiv (labels B h)).mp ((firstStable B h).separating (secondStable B h))
  apply sum_nodal s
  intro κ d
  rw [GiventalCorollaSeparatingRealization.pullback_eq_realize B h U ψ Z hc hp h₁ N Sq Kψ hK H
    G J s κ d dual, sub_self, smul_zero]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

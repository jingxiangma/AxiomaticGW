/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundaryComparison
public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness

/-! # Restricting a smooth decorated summand of an imported surface packet

The raw stratum is identified with its cotangent and kappa monomial by the
corolla forgetful recurrence at its ambient genus. The one-edge common refinements
evaluate that monomial on the normalization. The packet keeps its actual weight
on this summand and all other terms in its complementary sum. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalCorollaGeometricExpansion GiventalRefinementGeometricComparison PsiBoundaryExpansion
open scoped TensorProduct

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {C : StableCurveCohomology K} (I : StableCurveIntegration C) (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (G : GluingForgetfulCompatibility F N)
    {g h : ℕ} {S V : Type} [Fintype S] [Fintype V]

section Handle

variable (J : ForgetfulNonseparatingComposition U N)
    (A : (L : Type) → [Fintype L] → StrataRealization C (g + 1) L)
    (hc : ∀ (L : Type) [Fintype L] (s : StableArity (g + 1) L),
      (A L).CorollaForgetfulCompatible (A (Option L)) U s)
    (hψ : ∀ (L : Type) [Fintype L] (s : StableArity (g + 1) L), (A L).LegPsiCompatible ψ s)
    (h₁ : ∀ (L : Type) [Fintype L] (s : StableArity (g + 1) L),
      (A L).map (StrataModule.basis (TautologicalStratum.fundamental (g + 1) L s)) = 1)

include hc hψ h₁ Sq Kψ hK H G J in
/-- Evaluate one supported smooth summand on a handle boundary, including all
its positive kappa factors, under injectivity of the normalization pairing. -/
theorem surface_smooth_handle (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (a : S → ι → NovikovSeries D K)
    (hw : (TautologicalStratum.oneVertex (g + 1) S s κ d).codimension ≤ n)
    (dual : Function.Injective (fun y : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (y * z))) :
    let x := TautologicalStratum.oneVertex (g + 1) S s κ d
    let w := frame.surfaceTermWeight c β hβ x a
    C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) (A S) a) =
      w • handleExpansion U ψ s κ d +
        C.nonseparating g S s (frame.surfaceClassExcept c β hβ (A S) a x) := by
  dsimp only
  have hv : (A S).map (StrataModule.basis (TautologicalStratum.oneVertex (g + 1) S s κ d)) =
      smoothClass U ψ s κ d :=
    StrataRealization.map_decorated_corolla A U ψ hc hψ h₁ N Sq Kψ hK H s κ d
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add, map_smul, hv,
    GiventalCorollaGeometricExpansion.handle U ψ G J s κ d dual]

include hc hψ h₁ Sq Kψ hK H G J in
/-- Test the handle pullback of the whole packet against any insertion on the
normalization. The pairing formula uses the primitive pushforward composition law. -/
theorem surface_smooth_handle_pair (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (a : S → ι → NovikovSeries D K)
    (hw : (TautologicalStratum.oneVertex (g + 1) S s κ d).codimension ≤ n)
    (z : C.H g (Option (Option S))) :
    let x := TautologicalStratum.oneVertex (g + 1) S s κ d
    let w := frame.surfaceTermWeight c β hβ x a
    let rest := C.nonseparating g S s (frame.surfaceClassExcept c β hβ (A S) a x)
    I.integrate g _ (StableArity.double_option_iff.mpr s)
      (C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) (A S) a) * z) =
      w * I.integrate g _ (StableArity.double_option_iff.mpr s) (handleExpansion U ψ s κ d * z) +
        I.integrate g _ (StableArity.double_option_iff.mpr s) (rest * z) := by
  dsimp only
  have hv : (A S).map (StrataModule.basis (TautologicalStratum.oneVertex (g + 1) S s κ d)) =
      smoothClass U ψ s κ d :=
    StrataRealization.map_decorated_corolla A U ψ hc hψ h₁ N Sq Kψ hK H s κ d
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add, map_smul, hv,
    add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    GiventalCorollaGeometricExpansion.handle_pair U ψ G J s κ d z]

end Handle

section Separating

variable (J : ForgetfulSeparatingComposition U F)
    (A : (L : Type) → [Fintype L] → StrataRealization C (g + h) L)
    (hc : ∀ (L : Type) [Fintype L] (s : StableArity (g + h) L),
      (A L).CorollaForgetfulCompatible (A (Option L)) U s)
    (hψ : ∀ (L : Type) [Fintype L] (s : StableArity (g + h) L), (A L).LegPsiCompatible ψ s)
    (h₁ : ∀ (L : Type) [Fintype L] (s : StableArity (g + h) L),
      (A L).map (StrataModule.basis (TautologicalStratum.fundamental (g + h) L s)) = 1)

include hc hψ h₁ Sq Kψ hK H G J in
/-- Evaluate one supported smooth summand on a separating boundary, including all
its positive kappa factors, under injectivity of the normalization pairing. -/
theorem surface_smooth_separating (s : StableArity g (Option S)) (t : StableArity h (Option V))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ V → ℕ) (a : S ⊕ V → ι → NovikovSeries D K)
    (hw : (TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d).codimension ≤ n)
    (dual : Function.Injective (fun y : C.H g (Option S) ⊗[K] C.H h (Option V) ↦
      fun z ↦ I.tensorIntegral g h _ _ s t (y * z))) :
    let x := TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d
    let w := frame.surfaceTermWeight c β hβ x a
    C.separating g h S V s t (frame.surfaceClass c β hβ (g + h) (A (S ⊕ V)) a) =
      w • separatingExpansion U ψ s t κ d +
        C.separating g h S V s t (frame.surfaceClassExcept c β hβ (A (S ⊕ V)) a x) := by
  dsimp only
  have hv : (A (S ⊕ V)).map (StrataModule.basis
      (TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d)) =
      smoothClass U ψ (s.separating t) κ d :=
    StrataRealization.map_decorated_corolla A U ψ hc hψ h₁ N Sq Kψ hK H (s.separating t) κ d
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add, map_smul, hv,
    GiventalCorollaGeometricExpansion.separating U ψ G J s t κ d dual]

include hc hψ h₁ Sq Kψ hK H G J in
/-- Test the separating pullback of the whole packet against any insertion on the
normalization. The pairing formula uses the primitive pushforward composition law. -/
theorem surface_smooth_separating_pair (s : StableArity g (Option S)) (t : StableArity h (Option V))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ V → ℕ) (a : S ⊕ V → ι → NovikovSeries D K)
    (hw : (TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d).codimension ≤ n)
    (z : C.H g (Option S) ⊗[K] C.H h (Option V)) :
    let x := TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d
    let w := frame.surfaceTermWeight c β hβ x a
    let rest := C.separating g h S V s t (frame.surfaceClassExcept c β hβ (A (S ⊕ V)) a x)
    I.tensorIntegral g h _ _ s t
      (C.separating g h S V s t (frame.surfaceClass c β hβ (g + h) (A (S ⊕ V)) a) * z) =
      w * I.tensorIntegral g h _ _ s t (separatingExpansion U ψ s t κ d * z) +
        I.tensorIntegral g h _ _ s t (rest * z) := by
  dsimp only
  have hv : (A (S ⊕ V)).map (StrataModule.basis
      (TautologicalStratum.oneVertex (g + h) (S ⊕ V) (s.separating t) κ d)) =
      smoothClass U ψ (s.separating t) κ d :=
    StrataRealization.map_decorated_corolla A U ψ hc hψ h₁ N Sq Kψ hK H (s.separating t) κ d
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add, map_smul, hv,
    add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    GiventalCorollaGeometricExpansion.separating_pair U ψ G J s t κ d z]

end Separating

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

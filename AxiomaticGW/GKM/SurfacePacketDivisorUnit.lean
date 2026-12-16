/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTestPrecision
public import AxiomaticGW.GKM.GiventalFirstOrderFlatUnit
public import AxiomaticGW.GKM.GiventalActionTensor

/-! # Divisor precision for the flat unit of a surface packet

The submitted unit becomes the constant vector of idempotents within the
retained energy window. A test on the space with the additional marking
bounds the loop order needed on both sides of the forgetful comparison. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : B) (hb : β ∈ D.bounded E) {S : Type} [Fintype S] {g : ℕ} {C : StableCurveCohomology K}

/-- In the energy quotient the unit of the original surface basis is exactly
the inserted topological unit in the submitted idempotent coordinates. -/
theorem surfaceClass_with_unit (Z : StrataRealization C g (Option S))
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceClass c β hb g Z (Option.elim' u a) =
      graphClass c β hb g Z (fun t ↦ Option.elim t 1 (fun s ↦ P *ᵥ a s)) := by
  have hu (i : ι) : project D E ((P *ᵥ u) i) = project D E 1 := by
    rw [map_one]
    exact congrFun ((frame.restrict_project u).trans frame.unit_eq) i
  let a' (t : Option S) := Option.elim t (1 : ι → NovikovSeries D K) (fun s ↦ P *ᵥ a s)
  have hs (t : Option S) (i : ι) (b : B) (h : b ∈ D.bounded E) :
      (P *ᵥ Option.elim' u a t) i b = a' t i b := by
    cases t with
    | none => exact (quotient_eq_iff D E _ _).mp (hu i) b h
    | some _ => rfl
  exact GiventalNovikovRestriction.graphClass_restrict le_rfl c β hb g Z _ a' hs

/-- If the homogeneous test leaves at most one degree unfilled upstairs, the
full surface-unit discrepancy equals the discrepancy at loop order one,
including when the untested class would require a higher-order packet. -/
theorem unit_test_first_order (h₁ : 1 ≤ n) (s : StableArity g S)
    (Z : StrataRealization C g S) (Z' : StrataRealization C g (Option S))
    (a : S → ι → NovikovSeries D K) {q : ℕ} (z : C.H g (Option S))
    (hz : z ∈ (C.H g (Option S)).degree q) (hd : StableArity.dimension g (Option S) ≤ q + 1) :
    let c₁ := c.restrictEnergy (le_refl E) h₁
    (C.forget g S s (frame.surfaceClass c β hb g Z a) -
      frame.surfaceClass c β hb g Z' (Option.elim' u a)) * z =
      (C.forget g S s (graphClass c₁ β hb g Z (fun t ↦ P *ᵥ a t)) -
        graphClass c₁ β hb g Z' (fun t ↦ Option.elim t 1 (fun i ↦ P *ᵥ a i))) * z := by
  dsimp only
  rw [sub_mul, sub_mul, ← frame.surfaceClass_with_unit]
  let c₁ := c.restrictEnergy (le_refl E) h₁
  have part {V : Type} [Fintype V] (Y : StrataRealization C g V) (a₀ : V → ι → NovikovSeries D K)
      (L : C.H g V →ₗ[K] C.H g (Option S))
      (kill : ∀ d > 1, ∀ y ∈ (C.H g V).degree d, L y = 0) :
      L (frame.surfaceClass c β hb g Y a₀) = L (frame.surfaceClass c₁ β hb g Y a₀) :=
    GiventalNovikovRestriction.surfaceClass_test_agree le_rfl frame frame c c₁ β hb h₁ le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) a₀ a₀ (fun _ _ _ _ ↦ rfl) Y L kill
  apply congrArg₂ (· - ·)
  · apply part Z a ((LinearMap.mulRight K z).comp (C.forget g S s).toLinearMap)
    intro d high y hy
    exact C.eq_zero_of_dimension_lt _ _ s.option _ _
      (SetLike.mul_mem_graded (C.forget_degree g S s d y hy) hz) (by omega)
  · apply part Z' (Option.elim' u a) (LinearMap.mulRight K z)
    intro d high y hy
    exact C.eq_zero_of_dimension_lt _ _ s.option _ _ (SetLike.mul_mem_graded hy hz) (by omega)

open GiventalDivisorUnit

variable {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (NS : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (geom : FirstOrderUnitRealization U F NS ψ Z g)

include geom in
/-- The complete first-order packet in the submitted surface basis satisfies
the flat-unit axiom, as an equality of classes at each retained curve. -/
theorem surface_first_order_unit
    (c₁ : GiventalNovikovJet.Certified D E 1 m v R T) (s : StableArity g S)
    (a : S → ι → NovikovSeries D K) :
    C.forget g S s (frame.surfaceClass c₁ β hb g (Z _ _) a) =
      frame.surfaceClass c₁ β hb g (Z _ _) (Option.elim' u a) := by
  rw [frame.surfaceClass_with_unit]
  exact graphClass_unit U F NS ψ Z geom c₁ (coeffAtLinear ⟨β, hb⟩).toAddMonoidHom s
    (fun t ↦ P *ᵥ a t)

include geom in
/-- Inserting the submitted unit equals forgetful pullback for every packet
when tested against a class one degree below the top or higher upstairs. -/
theorem surface_unit_mul_divisor (h₁ : 1 ≤ n) (s : StableArity g S)
    (a : S → ι → NovikovSeries D K) {q : ℕ} (z : C.H g (Option S))
    (hz : z ∈ (C.H g (Option S)).degree q) (hd : StableArity.dimension g (Option S) ≤ q + 1) :
    C.forget g S s (frame.surfaceClass c β hb g (Z _ _) a) * z =
      frame.surfaceClass c β hb g (Z _ _) (Option.elim' u a) * z := by
  apply sub_eq_zero.mp
  rw [← sub_mul, frame.unit_test_first_order c β hb h₁ s _ _ a z hz hd]
  have e := graphClass_unit U F NS ψ Z geom (c.restrictEnergy (le_refl E) h₁)
    (coeffAtLinear (D := D) (E := E) ⟨β, hb⟩).toAddMonoidHom s (fun t ↦ P *ᵥ a t)
  change C.forget g S s (graphClass _ β hb _ _ _) = graphClass _ β hb _ _ _ at e
  rw [e, sub_self, zero_mul]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

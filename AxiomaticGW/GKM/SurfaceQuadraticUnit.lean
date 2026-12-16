/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketDivisorUnit

/-! # The remaining flat-unit term in dimension two

Reduce the unit equation modulo the degree-two submodule. The lower
terms agree by first-order sewing. Integration on the top submodule
detects the remaining difference when its restriction is injective.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalDivisorUnit

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n g : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (hn : 1 ≤ n) (β : B) (hb : β ∈ D.bounded E) {S : Type} [Fintype S]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    {Z : ∀ j V, [Fintype V] → StrataRealization C j V}
    (geom : FirstOrderUnitRealization U F N ψ Z g) (s : StableArity g S)
    (hd : StableArity.dimension g (Option S) ≤ 2) (a : S → ι → NovikovSeries D K)

include hn geom hd

/-- The defect of the full unit equation has pure codimension two whenever
the space with the additional marking has dimension at most two. -/
theorem surface_unit_difference_degree_two :
    frame.surfaceClass c β hb g (Z g (Option S)) (Option.elim' u a) -
      C.forget g S s (frame.surfaceClass c β hb g (Z g S) a) ∈
        (C.H g (Option S)).degree 2 := by
  let L := ((C.H g (Option S)).degree 2).mkQ
  let c₁ := c.restrictEnergy (le_refl E) hn
  have part {V : Type} [Fintype V] (Y : StrataRealization C g V) (b : V → ι → NovikovSeries D K)
      (f : C.H g V →ₗ[K] C.H g (Option S))
      (hf : ∀ d y, y ∈ (C.H g V).degree d → f y ∈ (C.H g (Option S)).degree d) :
      L (f (frame.surfaceClass c β hb g Y b)) = L (f (frame.surfaceClass c₁ β hb g Y b)) := by
    apply GiventalNovikovRestriction.surfaceClass_test_agree le_rfl frame frame c c₁ β hb hn le_rfl
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) b b (fun _ _ _ _ ↦ rfl) Y (L.comp f)
    intro d high y hy
    rcases (show d = 2 ∨ StableArity.dimension g (Option S) < d by omega) with rfl | h
    · exact (Submodule.Quotient.mk_eq_zero _).mpr (hf _ y hy)
    · rw [LinearMap.comp_apply, C.eq_zero_of_dimension_lt _ _ s.option _ _ (hf _ y hy) h, map_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change L (_ - _) = 0
  have upstairs := part (Z g (Option S)) (Option.elim' u a) LinearMap.id (fun _ _ h ↦ h)
  simp only [LinearMap.id_apply] at upstairs
  have downstairs := part (Z g S) a (C.forget g S s).toLinearMap (C.forget_degree g S s)
  simp only [AlgHom.toLinearMap_apply] at downstairs
  rw [map_sub, upstairs, downstairs, frame.surface_first_order_unit β hb U F N ψ Z geom c₁ s,
    sub_self]

/-- Under injectivity on codimension two, the unweighted integral with one
unit insertion is the only further test needed for the full class equation. -/
theorem surface_unit_iff_integral_zero
    (detect : ∀ x ∈ (C.H g (Option S)).degree 2, I.integrate g _ s.option x = 0 → x = 0) :
    frame.surfaceClass c β hb g (Z g (Option S)) (Option.elim' u a) =
      C.forget g S s (frame.surfaceClass c β hb g (Z g S) a) ↔
    I.integrate g _ s.option
      (frame.surfaceClass c β hb g (Z g (Option S)) (Option.elim' u a)) = 0 := by
  have vanishes (x : C.H g S) : I.integrate g _ s.option (C.forget g S s x) = 0 := by
    rw [← U.integrate_push g S s, ← mul_one (C.forget g S s x), U.projection_formula,
      U.push_eq_zero_of_degree_zero g S s 1 SetLike.GradedOne.one_mem, mul_zero, map_zero]
  constructor
  · intro h
    rw [h, vanishes]
  · intro h
    apply sub_eq_zero.mp
    apply detect _ (frame.surface_unit_difference_degree_two c hn β hb geom s hd a)
    rw [map_sub, h, vanishes, sub_zero]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

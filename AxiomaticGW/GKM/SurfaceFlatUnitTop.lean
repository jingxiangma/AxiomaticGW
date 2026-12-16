/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceQuadraticUnit
public import AxiomaticGW.GKM.SurfaceFlatUnit
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # The unit equation from a labelled top integral

Use the actual projected unit in the submitted basis. After restriction
to moving coordinates the unit is the vector of ones. A relabelled
integral at that vector suffices for the top-degree comparison.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients Matrix GiventalDivisorUnit GiventalNovikovGraphAction

variable {B ι S V : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype V] {D : EffectiveCurveMonoid B}
    {E n g : ℕ} {m h u : ι → NovikovSeries D Coefficient}
    {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    {Z : ∀ j W, [Fintype W] → StrataRealization C j W}
    (frame : Certified D E m P Q η u)
    (J : GiventalNovikovJet.Certified D E n m h R T)
    (hn : 1 ≤ n) (v : ι → Coefficient) (hu : u = fun i ↦ NovikovSeries.C D (v i))
    (β : B) (hb : β ∈ D.bounded E)

include hn hu in
/-- Test the unit on a convenient ordered set of labels. The integral must
vanish for the moving states at this curve class. Detection is required only
in degree two of the cohomology of the curve with the additional marking. -/
theorem flatTensor_unit_of_top_integral
    (geom : FirstOrderUnitRealization U F N ψ Z g) (s : StableArity g S)
    (hd : StableArity.dimension g (Option S) ≤ 2)
    (detect : ∀ x ∈ (C.H g (Option S)).degree 2, I.integrate g _ s.option x = 0 → x = 0)
    {Y : StrataRealization C g V} (t : StableArity g V) (e : V ≃ Option S)
    (hY : Y.RelabelCompatible (Z g (Option S)) t s.option e)
    (vanish : ∀ b : V → ι → NovikovSeries D Coefficient, b (e.symm none) = 1 →
      I.integrate g V t (graphClass J β hb g Y b) = 0) (a : S → ι → Coefficient) :
    frame.flatTensor J β hb g (Z g (Option S)) (fun | none => v | some i => a i) =
      C.forget g S s (frame.flatTensor J β hb g (Z g S) a) := by
  letI : Algebra ℚ (GiventalNovikovEdge.Coefficients D Coefficient E) :=
    GiventalNovikovEdge.rationalAlgebra D Coefficient E
  let b := fun s i ↦ NovikovSeries.C D (a s i)
  let withUnit : Option S → ι → Coefficient := fun | none => v | some j => a j
  have lift : (fun s i ↦ NovikovSeries.C D (withUnit s i)) = Option.elim' u b := by
    funext s
    cases s
    · exact hu.symm
    · rfl
  change frame.flatTensor J β hb g (Z g (Option S)) withUnit = _
  rw [flatTensor_apply, flatTensor_apply, lift]
  apply (frame.surface_unit_iff_integral_zero J hn β hb geom s hd b detect).mpr
  rw [frame.surfaceClass_with_unit, graphClass,
    ← (factors J).graphClass_relabel _ Y _ t s.option e hY, I.integrate_rename]
  apply vanish
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Option.elim_none]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleSewing
public import AxiomaticGW.GKM.Fixtures.PrimitiveNovikovFrame

/-! # First-order elliptic sewing in the submitted surface basis

After changing each old surface state to the moving idempotent basis, a connected
elliptic cut inserts the same idempotent at both new flags. Its inverse norm
multiplies the whole genus-zero graph coefficient before extracting the requested
Novikov degree. The native primitive packets have exactly this first-order jet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open Matrix GiventalNovikovEdge GiventalNovikovGraphAction GiventalEllipticSelfPullback
open GiventalEllipticHandleContraction GiventalEllipticDivisorShapes

local instance {B K : Type*} [AddCancelCommMonoid B] [DecidableEq B]
    [CommRing K] [Algebra ℚ K] {D : EffectiveCurveMonoid B} {E : ℕ} :
    Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

namespace GiventalNovikovFrame.Certified

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    {S : Type} [Fintype S] [DecidableEq S]

/-- At every stable elliptic arity and each retained effective curve class, the first-order
surface packet restricts to the inverse-metric contraction of its rational packet. -/
theorem surface_elliptic_handle_sewing (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E 1 g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s n e)
    (a : S → ι → NovikovSeries D K) :
    C.nonseparating 0 S s (frame.surfaceClass c β hβ 1 (Z 1 S) a) =
      ∑ i, (factors c).graphClass
        (fun x ↦ coeffAt ⟨β, hβ⟩ (project D E (h i) * x)) 0 (Z 0 (Option (Option S)))
        (inputs i (fun t ↦ P *ᵥ a t)) :=
  GiventalEllipticHandleSewing.sewing_map c
    (coeffAtLinear (K := K) (D := D) (E := E) ⟨β, hβ⟩).toAddMonoidHom
    U F N ψ Z s geom n e cutGeom (fun t ↦ P *ᵥ a t)

end GiventalNovikovFrame.Certified

namespace PrimitiveNovikovWindow

open EquivariantCoefficients
open BlowupQuantumIdempotents (Index)
variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {S : Type} [Fintype S] [DecidableEq S]

/-- The native primitive frame and its certified loop and translation give first-order
elliptic sewing for every target, in all curve classes inside its primitive energy window. -/
theorem surface_elliptic_handle_sewing (β : X.Curve) (hβ : β ∈ X.effective.bounded (bound X))
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s n e)
    (a : S → Index X → NovikovSeries X.effective Coefficient) :
    C.nonseparating 0 S s ((frame X).surfaceClass (certified X) β hβ 1 (Z 1 S) a) =
      ∑ i, (factors (certified X)).graphClass (fun x ↦
        coeffAt ⟨β, hβ⟩ (project X.effective (bound X) (seriesInverseNorm X i) * x))
        0 (Z 0 (Option (Option S))) (inputs i (fun t ↦ forwardSeries X *ᵥ a t)) :=
  (frame X).surface_elliptic_handle_sewing (certified X) β hβ U F N ψ Z s geom n e cutGeom a

end PrimitiveNovikovWindow
end AxiomaticGW.GKM

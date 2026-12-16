/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPairSource

/-! # Forgetting the translation marking on a classical projector

For constant maps both evaluations have the same image. Once the old marking
selects one fixed point, inserting its projector at the new marking has the
same effect as inserting the flat unit there. This comparison precedes any
cotangent multiplication or integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicProjector

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GenusTwoLocalizationClass
open GenusTwoClassicalPairGeometry
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicAction (vertex restrictions_projector)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    {P : PsiClasses C} {I : StableCurveIntegration C}

/-- At the zero curve class a repeated projector is a forgetful pullback.
Only the class identity and the unit identification are needed. -/
theorem pullback {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ}
    {IQ : StableCurveIntegration CQ} {D : HodgeClasses CQ} (B : MarkedBaseChange PQ IQ P I 2)
    (h : ∀ a : Fin 2 → Index X → Coefficient, F.omega 2 (Fin 2) (stable 2) 0 a =
      fixedPointClass X B D ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1))
    (hu : F.unit = Pi.single (request X).unitIndex 1) (i : Index X) :
    vertex X F i (stable 1).option = C.forget 2 (Fin 1) (stable 1) (vertex X F i (stable 1)) := by
  let e := finSuccEquiv' (1 : Fin 2)
  have e0 : e 0 = some 0 := by decide
  have e1 : e 1 = none := by decide
  have marked (a : Option (Fin 1) → Index X → Coefficient) :
      F.omega 2 _ (stable 1).option 0 a =
        C.rename 2 _ _ (stable 2) (stable 1).option e
          (fixedPointClass X B D ((request X).restrictions *ᵥ a (some 0))
            ((request X).restrictions *ᵥ a none)) := by
    have hr : C.rename 2 _ _ (stable 2) (stable 1).option e
          (F.omega 2 _ (stable 2) 0 (a ∘ e)) = F.omega 2 _ (stable 1).option 0 a :=
      congrArg (fun f ↦ f a) (F.relabel 2 _ _ (stable 2) (stable 1).option e 0)
    rw [← hr, h, Function.comp_apply, Function.comp_apply, e0, e1]
  have unit := (accepted X).unit_eq
  rw [(accepted X).restrictions_eq] at unit
  rw [vertex, vertex, ← F.unit_insert, marked, marked]
  simp only [hu, mulVec_single_one, unit, restrictions_projector, fixedPointClass]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · rw [hji, Pi.single_eq_same, Pi.one_apply]
  · rw [Pi.single_eq_of_ne hji, zero_mul, zero_mul]

variable (P I)

/-- Shared rational data, constant-map localization with arbitrary insertions,
and the toric flat unit. -/
structure Geometry where
  /-- Rational stable-curve cohomology. -/
  curves : StableCurveCohomology ℚ
  /-- Cotangent classes before base change. -/
  psi : PsiClasses curves
  /-- Integration before base change. -/
  integration : StableCurveIntegration curves
  /-- Chern classes of the Hodge bundle. -/
  hodge : HodgeClasses curves
  /-- Rational Hodge relations and geometric operations. -/
  rational : CurveGeometry psi integration hodge
  /-- Extension of coefficients on the two-marked space. -/
  base : MarkedBaseChange psi integration P I 2
  /-- Both evaluations of a constant map select the same fixed point. -/
  realization : ∀ a : Fin 2 → Index X → Coefficient, F.omega 2 (Fin 2) (stable 2) 0 a =
    fixedPointClass X base hodge ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1)
  /-- The unit is the surface basis element certified by the restriction table. -/
  unit_eq : F.unit = Pi.single (request X).unitIndex 1

variable {X F P I}

/-- The class identity with both markings restricted to one projector. -/
def Geometry.source (G : Geometry X F P I) : PrimitiveCubicPairSource.Geometry X F P I :=
  PrimitiveCubicPairSource.ofClass X F P I G.rational G.base G.realization

/-- Forget the translation marking at the class level. -/
theorem Geometry.pullback (G : Geometry X F P I) (i : Index X) :
    vertex X F i (stable 1).option = C.forget 2 (Fin 1) (stable 1) (vertex X F i (stable 1)) :=
  PrimitiveCubicProjector.pullback X F G.base G.realization G.unit_eq i

/-- The extra-mark source moment, with the old cotangent factor retained. -/
theorem Geometry.extra (G : Geometry X F P I) (i : Index X) (m : Fin 3) :
    I.integrate 2 _ (stable 1).option
      (P.psi 2 _ (stable 1).option (some 0) *
        (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * vertex X F i (stable 1).option)) =
      PrimitiveCubicSmooth.pair X i (m.val + 2) :=
  G.source.extra i m

end AxiomaticGW.GKM.PrimitiveCubicProjector

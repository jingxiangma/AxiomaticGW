/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairGeometry

/-! # The extra translation marking on a classical genus-two vertex

The two marked insertions carry the same fixed projector. The geometric input
is a degree-zero class identity before integration. Relabelling the original
mark and the translation mark in that order lets the rational Hodge calculation
determine every required mixed cotangent integral.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicPairSource

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GenusTwoLocalizationClass
open GenusTwoClassicalPairGeometry
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent)
open PrimitiveCubicAction (vertex restrictions_projector)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)

/-- Rational curve geometry and the diagonal part of constant-map localization
for the ungraded curve-class theory. -/
structure Geometry where
  /-- Rational stable-curve cohomology. -/
  curves : StableCurveCohomology ℚ
  /-- Rational cotangent classes. -/
  psi : PsiClasses curves
  /-- Integration on the rational theory. -/
  integration : StableCurveIntegration curves
  /-- Chern classes of the Hodge bundle. -/
  hodge : HodgeClasses curves
  /-- Geometric operations and relations for the rational Hodge calculation. -/
  rational : CurveGeometry psi integration hodge
  /-- Extension of coefficients on the two-marked space. -/
  base : MarkedBaseChange psi integration P I 2
  /-- The fixed-projector vertex at the zero curve class. -/
  realization : ∀ i : Index X, vertex X F i (stable 2) =
    base.lift (hodgeFactor hodge 2 (tangent X i 1) * hodgeFactor hodge 2 (tangent X i 0))

/-- Restrict the arbitrary-input constant-map class identity to projectors. -/
def ofClass {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} (R : CurveGeometry PQ IQ D) (B : MarkedBaseChange PQ IQ P I 2)
    (h : ∀ a : Fin 2 → Index X → Coefficient, F.omega 2 (Fin 2) (stable 2) 0 a =
      fixedPointClass X B D ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1)) :
    Geometry X F P I where
  curves := CQ
  psi := PQ
  integration := IQ
  hodge := D
  rational := R
  base := B
  realization := by
    intro i
    rw [vertex, h, restrictions_projector, fixedPointClass, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul, one_smul]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_mul, zero_smul]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

variable {X F P I}

/-- The two-marked part of the source moments of the cubic action. -/
theorem Geometry.extra (G : Geometry X F P I) (i : Index X) (m : Fin 3) :
    I.integrate 2 _ (stable 1).option
      (P.psi 2 _ (stable 1).option (some 0) *
        (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * vertex X F i (stable 1).option)) =
      PrimitiveCubicSmooth.pair X i (m.val + 2) := by
  let e := finSuccEquiv' (1 : Fin 2)
  have e0 : e 0 = some 0 := by decide
  have e1 : e 1 = none := by decide
  have hv : C.rename 2 _ _ (stable 2) (stable 1).option e (vertex X F i (stable 2)) =
      vertex X F i (stable 1).option :=
    congrArg (fun f ↦ f (fun _ ↦ (tables X).inverse.col i))
      (F.relabel 2 _ _ (stable 2) (stable 1).option e 0)
  calc
    _ = I.integrate 2 _ (stable 2)
          (vertex X F i (stable 2) * P.monomial 2 _ (stable 2) ![1, m.val + 2]) := by
      rw [← I.integrate_rename 2 _ _ (stable 2) (stable 1).option e]
      congr 1
      simp only [PsiClasses.monomial, Fin.prod_univ_two, map_mul, hv, map_pow,
        P.rename_psi, e0, e1, cons_val_zero, cons_val_one, pow_one]
      ac_rfl
    _ = _ := by
      rw [G.realization, G.base.pair_hodge, G.rational.integral]
      rfl

end AxiomaticGW.GKM.PrimitiveCubicPairSource

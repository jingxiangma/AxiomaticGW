/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNodeSeries

/-! # Cotangent pairing of an ordered elliptic bridge

The old cotangent kills the degree-four remainder of the two smoothing
series. The three retained node moments and the signed tangent identities
give the product of two elliptic volumes, before the moving edge factor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicBridgePairing

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable separatingTransport)
open PrimitiveCubicAction (vertex Moments)
open StableBridgeLocalization (bridge)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C) (S : SeparatingPushforward C I)
    (H : Moments X F P I) (i j : Index X) (u : Coefficientˣ)

include H in
/-- The two Euler factors normalize the cotangent test of the ordered bridge.
The marking on the left distinguishes the two elliptic components. -/
theorem pairing
    (hi : (request X).euler i = (u : Coefficient) * ((request X).tangentSum i - (u : Coefficient)))
    (hj : (request X).euler j = -(u : Coefficient) *
      ((request X).tangentSum j - (-(u : Coefficient)))) :
    (request X).euler i * (request X).euler j * I.integrate 2 _ (stable 1)
      (P.psi 2 _ (stable 1) 0 * separatingTransport C
        (bridge P S markedStable unmarkedStable u
          (vertex X F i markedStable) (vertex X F j unmarkedStable))) = 1 / 576 := by
  have ht := PrimitiveCubicNodeSeries.series_sub P S
    (vertex X F i markedStable) (vertex X F j unmarkedStable) _ u.ne_zero
  have hz := I.integrate_of_degree_ne 2 _ (stable 1) _ _
    (SetLike.mul_mem_graded (P.psi_degree 2 _ (stable 1) 0) ht) (by decide)
  rw [mul_sub, map_sub, sub_eq_zero] at hz
  rw [PrimitiveCubicNodeSeries.bridge_eq, hz]
  simp only [mul_add, map_add, mul_smul_comm, map_smul, smul_eq_mul,
    PrimitiveCubicAction.node_eq X F P I S H, PrimitiveCubicSplit.value_eq,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hb := PrimitiveCubicBackground.bridge X i j _ u.ne_zero hi hj
  linear_combination (norm := (field_simp [u.ne_zero]; ring)) (-(u : Coefficient)⁻¹) * hb

end AxiomaticGW.GKM.PrimitiveCubicBridgePairing

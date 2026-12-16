/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicStabilization

/-! # Cotangent pairing at a marked rational tip

After stabilization the attaching flag on the genus-two component carries
the marking. Only the four positive classical cotangent moments contribute.
The edge deformation and the restriction at the far end are external.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicCarriedPairing

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassicalAncestors (weight)
open PrimitiveCubicAction (vertex)
open StableBridgeLocalization (flag)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (H : PrimitiveCubicAction.Moments X F P I) (i : Index X) (u : Coefficientˣ)

local notation "p" => P.psi 2 (Fin 1) (stable 1) 0
local notation "V" => vertex X F i (stable 1)

include H in
/-- With the Euler factor at the genus-two end, the stabilized first cotangent
pairing is independent of the outgoing tangent character. -/
theorem pairing (hi : (request X).euler i =
      (u : Coefficient) * ((request X).tangentSum i - (u : Coefficient))) :
    (request X).euler i * I.integrate 2 _ (stable 1) (p * (V * flag P (stable 1) 0 u)) =
      1 / 1152 := by
  have hm (k : Fin 4) : I.integrate 2 _ (stable 1) (p ^ (k.val + 1) * V) =
      weight X i (k.val + 1) :=
    (H.single i k).trans (PrimitiveCubicSmooth.single_eq X i ⟨k.val + 1, by omega⟩)
  have h₀ := hm 0
  simp only [Fin.val_zero, zero_add, pow_one] at h₀
  have hk (m : Fin 3) : I.integrate 2 _ (stable 1)
      (p * (((u : Coefficient) ^ (m.val + 1))⁻¹ • (p ^ (m.val + 1) * V))) =
        weight X i (m.val + 2) / (u : Coefficient) ^ (m.val + 1) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc p, ← pow_succ',
      div_eq_inv_mul]
    exact congrArg (_ * ·) (hm ⟨m.val + 1, by omega⟩)
  have hc := I.integrate_of_degree_ne 2 _ (stable 1) _ _
    (SetLike.mul_mem_graded (P.psi_degree 2 _ (stable 1) 0)
      (PrimitiveCubicStabilization.carried P V u)) (by decide)
  rw [mul_sub, map_sub, sub_eq_zero, mul_smul_comm, map_smul, smul_eq_mul] at hc
  apply mul_left_cancel₀ u.ne_zero
  rw [mul_left_comm, hc, mul_add, map_add, h₀, Finset.mul_sum, map_sum]
  simp only [hk, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd]
  convert PrimitiveCubicBackground.smooth X i u u.ne_zero hi using 1 <;> ring

end AxiomaticGW.GKM.PrimitiveCubicCarriedPairing

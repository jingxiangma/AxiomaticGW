/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan

/-! # Two-marked degree-zero primary restricted to the exceptional wall

The two old states multiply pointwise in the fixed basis. When the first
state is supported on the exceptional wall, exactly its two endpoints
remain in the sum. At each, the genus-one Euler normalization cancels,
leaving the normalized Hodge numerator in the signed wall coordinates.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients Matrix
open EquivariantCalibrationReplay (request)
open EllipticPairStabilization (stable)
open GenusOnePsi (stableArity)
open EllipticPairHodge (contract_first contract_second)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "State" => Fin 4 → Coefficient
local notation "Π₀" => StateSpaceCertificate.Request.restrictions (request X)

variable {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N P)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

local notation "Primary" =>
  MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (C.H 1 (Fin 2))

/-- The classical input tensor of the two-marked ancestor expansion. -/
def diagonalClass : Primary :=
  primaryTensor (fun i j ↦ (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
    (fun t ↦ Π₀ *ᵥ ![Pi.single i 1, Pi.single j 1] t))

/-- The normalized Hodge numerator in the tangent and transverse weights. -/
def wallNumerator (N : NonseparatingPushforward C I) (w t : Coefficient) : C.H 1 (Fin 2) :=
  1 - ((w + t) / (w * t)) • EllipticPairVolumes.ellipticBoundary N stable

/-- Multilinear extension from the toric basis restricts both states before evaluation. -/
theorem diagonalClass_apply (u v : State) :
    diagonalClass H ![u, v] =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable ![Π₀ *ᵥ u, Π₀ *ᵥ v] := by
  have ht : diagonalClass H =
      ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable).compLinearMap
        (fun _ ↦ (Π₀).mulVecLin) := by
    apply primary_ext
    intro i j
    rw [diagonalClass, primaryTensor_single]
    rfl
  rw [ht, MultilinearMap.compLinearMap_apply]
  apply congrArg
  funext i
  fin_cases i <;> rfl

/-- Interchanging the states preserves this diagonal product at fixed marking labels. -/
theorem diagonalClass_swap (u v : State) :
    diagonalClass H ![u, v] = diagonalClass H ![v, u] := by
  rw [diagonalClass_apply, diagonalClass_apply,
    ← mul_one ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable ![Π₀ *ᵥ u, Π₀ *ᵥ v]),
    ← contract_first X H _ _ 1, contract_second, mul_one]

include L hL in
/-- For a first state supported on the exceptional wall, the two endpoints give
the full primary class in the original order of the flat inputs. -/
theorem diagonalClass_eq (u v : State) (hs : (Π₀ *ᵥ u) 0 = 0 ∧ (Π₀ *ᵥ u) 2 = 0) :
    diagonalClass H ![u, v] =
      ((Π₀ *ᵥ u) 1 * (Π₀ *ᵥ v) 1) • wallNumerator N (wallWeight false) (transverse false) +
      ((Π₀ *ᵥ u) 3 * (Π₀ *ᵥ v) 3) • wallNumerator N (wallWeight true) (transverse true) := by
  have ratio (r : Bool) :
      (request X).tangentSum (if r then 3 else 1) / (request X).euler (if r then 3 else 1) =
      ((wallWeight r : Coefficient) + transverse r) /
        ((wallWeight r : Coefficient) * transverse r) := by
    cases r
    · change x / ((x-y)*y) = (x-y+y) / ((x-y)*y)
      rw [sub_add_cancel]
    · change y / (x*(y-x)) = (y-x+x) / ((y-x)*x)
      rw [sub_add_cancel, mul_comm x]
  have r₁ := ratio false
  have r₃ := ratio true
  simp only [Bool.false_eq_true, ↓reduceIte] at r₁ r₃
  rw [diagonalClass_apply, EllipticPairClassicalMoments.omega X L H hL]
  have sum4 (f : BlowupQuantumIdempotents.Index X → Coefficient) :
      ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  simp only [sum4, hs.1, hs.2, zero_mul, zero_add, add_zero, r₁, r₃,
    wallNumerator, smul_sub, smul_smul, add_smul]
  exact (sub_add_sub_comm _ _ _ _).symm

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

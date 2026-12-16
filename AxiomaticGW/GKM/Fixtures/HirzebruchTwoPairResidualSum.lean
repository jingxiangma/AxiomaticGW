/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResidual

/-! # The two orientations recover the calibrated lower classes

A complete degree-two attachment is supported on the exceptional wall,
as is each of the two simultaneous primitive attachments. Thus the
degree-zero term in either case uses just the two endpoint numerators.
The remaining single attachment leaves the full primitive primary.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open GenusOnePsi (stableArity)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "State" => Fin 4 → Coefficient
local notation "res" => StateSpaceCertificate.Request.restrictions (request X)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Sum the residuals at the two distinguished endpoints, restricting the
same two flat inputs to each orientation. -/
def residualSum (u v : State) (i j : Fin 2) (a b : ℕ) : C.H 1 (Fin 2) :=
  let A := res *ᵥ u
  let B := res *ᵥ v
  residual U F N P (wallWeight false) (transverse false) (A 1) (A 3) (B 1) (B 3) i j a b +
  residual U F N P (wallWeight true) (transverse true) (A 3) (A 1) (B 3) (B 1) i j a b

variable {U F N P} (L : EllipticPairVolumes.Geometry U F N P)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (u v : State)

private theorem double_support (n : ℕ) :
    (res *ᵥ allCalibration (n+1) β u) 0 = 0 ∧
    (res *ᵥ allCalibration (n+1) β u) 2 = 0 := by
  rw [raisedTwo_eq]
  exact ⟨rfl, rfl⟩

include L hL

/-- The first label can take the entire class or a single primitive attachment. -/
theorem residualSum_first (a : ℕ) :
    residualSum U F N P u v 0 1 a 0 =
      diagonalClass H ![allCalibration (a+1) β u, v] +
      primitiveClass U F P H ![allCalibration (a+1) ε u, v] := by
  rw [diagonalClass_eq L H hL _ _ (double_support u a), primitiveClass_eq L H hL]
  simp only [residualSum, residual_first, raisedTwo_eq, raisedOne_eq, wallWeight, Units.val_mk0,
    transverse, neg_sub, add_sub_cancel]
  exact add_add_add_comm _ _ _ _

/-- With the labels exchanged, the raised state occupies the second position. -/
theorem residualSum_second (b : ℕ) :
    residualSum U F N P v u 1 0 b 0 =
      diagonalClass H ![u, allCalibration (b+1) β v] +
      primitiveClass U F P H ![u, allCalibration (b+1) ε v] := by
  rw [diagonalClass_swap, diagonalClass_eq L H hL _ _ (double_support v b),
    primitiveClass_eq L H hL]
  simp only [residualSum, residual_second, raisedTwo_eq, raisedOne_eq, wallWeight, Units.val_mk0,
    transverse, neg_sub, add_sub_cancel]
  exact add_add_add_comm _ _ _ _

/-- One attachment on each marking leaves the classical Hodge tensor. -/
theorem residualSum_mixed (a b : ℕ) :
    residualSum U F N P u v 0 1 a (b+1) -
      residualSum U F N P u v 0 1 a b * P.psi 1 _ stable 1 =
      diagonalClass H ![allCalibration (a+1) ε u, allCalibration (b+1) ε v] := by
  have hs : (res *ᵥ allCalibration (a+1) ε u) 0 = 0 ∧
      (res *ᵥ allCalibration (a+1) ε u) 2 = 0 := by
    rw [raisedOne_eq]
    exact ⟨rfl, rfl⟩
  rw [diagonalClass_eq L H hL _ _ hs, residualSum, residualSum, add_mul, add_sub_add_comm,
    residual_step L, residual_step L, raisedOne_eq, raisedOne_eq]
  rfl

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

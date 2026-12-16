/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerRows
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer

/-! # Binding original powers and flat states to the archived graph data

Keep the two restriction columns independent. Expansion of both flat
states commutes with localization, including on rows of integral zero.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "State" => Fin 4 → Coefficient
local notation "res" => StateSpaceCertificate.Request.restrictions (request X)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "D" => Fin 2 → ℕ

variable (terms : Raw) (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (x y : State)

/-- Reconstruct the full stabilized primary from its ordered basis values.
This calculation uses only bilinearity and works for arbitrary rows. -/
theorem pushClass_tensor :
    primaryTensor (fun i j ↦ pushClass U F N P terms ins (Pi.single i 1) (Pi.single j 1))
      ![x, y] = pushClass U F N P terms ins x y := by
  rw [primaryTensor_apply]
  simp only [pushClass, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_add, Finset.sum_add_distrib]
  congr 1 <;> simp only [Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_smul] <;>
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin 20))]
  all_goals
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring

variable {U F N P} (L : Geometry U F N P)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, let e := images (if r then 3 else 1) (if r then 1 else 3) i
      ins r i 0 j = SurfaceFrames.OneBlowup.request.restrictions e.1 j ∧
      ins r i 1 j = SurfaceFrames.OneBlowup.request.restrictions e.2 j)

include L hr

/-- Erasing both powers recovers the termwise primary before any integration. -/
theorem powerClass_zero :
    powerClass U F N P terms ins x y 0 = pushClass U F N P terms ins x y := by
  rw [powerClass_eq L terms hr, powerFromRows_zero, pushClass_eq L terms hr]

include hi in
/-- Both evaluations use the actual restriction matrix on the submitted basis. -/
theorem powerClass_walls (d : D) :
    powerClass U F N P terms ins x y d =
      powerWall U F N P (wallWeight false) (transverse false) 1 3 (res *ᵥ x) (res *ᵥ y) d +
      powerWall U F N P (wallWeight true) (transverse true) 3 1 (res *ᵥ x) (res *ᵥ y) d := by
  have bind (r : Bool) (i : Fin 20) :
      let e := images (if r then 3 else 1) (if r then 1 else 3) i
      (∑ j, ins r i 0 j * x j) = (res *ᵥ x) e.1 ∧
      (∑ j, ins r i 1 j * y j) = (res *ᵥ y) e.2 := by
    exact ⟨Finset.sum_congr rfl fun j _ ↦ congrArg (· * x j) (hi r i j).1,
      Finset.sum_congr rfl fun j _ ↦ congrArg (· * y j) (hi r i j).2⟩
  rw [powerClass_eq L terms hr]
  simp only [powerFromRows, leading_eq terms hr, fun r i ↦ (bind r i).1,
    fun r i ↦ (bind r i).2]
  rfl


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

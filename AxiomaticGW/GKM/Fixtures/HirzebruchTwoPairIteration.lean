/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer

/-! # Iterating the two original cotangent steps at class 2E

The mixed difference records the two simultaneous primitive attachments.
On each axis there is a choice between a single edge and a complete
degree-two tail. No descendant series or infinite sums are needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "State" => Fin 4 → Coefficient
local notation "res" => StateSpaceCertificate.Request.restrictions (request X)

open EllipticPairIteration (calibrated)

variable {C : StableCurveCohomology Coefficient} (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "Primary" => MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (V)

/-- The axes and the mixed cotangent difference determine the complete ordered
descendant class. The mixed term uses one degree-E attachment at each mark. -/
theorem iterate_transfer (D : ℕ → ℕ → V) (A₀ A₁ A₂ : Primary) (u v : State)
    (primary : D 0 0 = A₂ ![u, v])
    (first : ∀ a, D (a + 1) 0 - D a 0 * P.psi 1 _ stable 0 =
      A₀ ![allCalibration (a + 1) β u, v] + A₁ ![allCalibration (a + 1) ε u, v])
    (second : ∀ b, D 0 (b + 1) - D 0 b * P.psi 1 _ stable 1 =
      A₀ ![u, allCalibration (b + 1) β v] + A₁ ![u, allCalibration (b + 1) ε v])
    (mixed : ∀ a b, (D (a + 1) (b + 1) - D a (b + 1) * P.psi 1 _ stable 0) -
      (D (a + 1) b - D a b * P.psi 1 _ stable 0) * P.psi 1 _ stable 1 =
      A₀ ![allCalibration (a + 1) ε u, allCalibration (b + 1) ε v]) (a b : ℕ) :
    D a b = transferClass P allCalibration A₀ A₁ A₂ a b u v := by
  let R := fun k l ↦ D (k + 1) l - D k l * P.psi 1 _ stable 0
  have row (k : ℕ) := EllipticPairIteration.transfer (R k)
    (fun l ↦ A₀ ![allCalibration (k + 1) ε u, allCalibration (l + 1) ε v])
    (P.psi 1 _ stable 1) (mixed k) b
  have start (k : ℕ) : R k 0 =
      A₀ ![allCalibration (k + 1) β u, v] + A₁ ![allCalibration (k + 1) ε u, v] := first k
  have x := EllipticPairIteration.transfer (fun i ↦ D i b) (fun i ↦ R i b) (P.psi 1 _ stable 0)
    (fun _ ↦ rfl) a
  have y := EllipticPairIteration.transfer (D 0)
    (fun j ↦ A₀ ![u, allCalibration (j + 1) β v] + A₁ ![u, allCalibration (j + 1) ε v])
    (P.psi 1 _ stable 1) second b
  rw [x, y, primary, transferClass, calibrated]
  simp only [row, start, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    PsiClasses.monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_assoc, mul_comm (P.psi 1 _ stable 1 ^ _) (P.psi 1 _ stable 0 ^ _)]
  rw [← add_assoc]
  congr 1
  rw [add_right_comm]


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

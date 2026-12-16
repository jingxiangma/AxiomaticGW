/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer
public import AxiomaticGW.Surfaces.LowGenusAncestorDimension

/-! # Ordinary reduction of the two-marked exceptional double

On each of the three possible residual curves, only the six cotangent
monomials of total degree at most two contribute. The rational tails may
have arbitrary powers and both marks may acquire a tail.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open SmallQuantumGeneratorComparison (state)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "State" => Fin 4 → Coefficient

variable {C : StableCurveCohomology Coefficient}

local notation "Primary" =>
  MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (C.H 1 (Fin 2))

/-- The independent ancestor evaluator on the ordered pair of surface states. -/
def ordinaryMoment (c : (X).Curve) (r s : ℕ) (j l : Fin 4) : ℚ :=
  SurfaceGenusOne.ancestorValue X
    (SurfaceAncestorKey.ofLabels 1 (Fin 2) stable c ![r, s] ![state X j, state X l])

/-- The six possible ancestor tests on a primary class tensor at a given curve. -/
def Moments (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (c : (X).Curve) (A : Primary) : Prop :=
  ∀ (r s : ℕ), r + s ≤ 2 → ∀ (j l : Fin 4), Specializes
    (I.integrate 1 _ stable
      (A ![Pi.single j 1, Pi.single l 1] * ψ.monomial 1 _ stable ![r, s]))
    (ordinaryMoment c r s j l)

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

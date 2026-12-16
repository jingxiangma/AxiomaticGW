/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerStep
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResidualSum
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerBinding
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairIteration

/-! # Original powers and calibrated transfer at the exceptional double

Compare the direct pushforward to the descendant–ancestor expansion as
classes on the two-marked elliptic curve. The derivation uses the Hodge
and restriction data on the two lower curves and the primary archive.
It requires neither top-degree detection nor a numerical descendant table.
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

variable {C : StableCurveCohomology Coefficient}
variable {Z : StrataRealization C 1 (Fin 2)} {W : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z W)
    (L : Geometry G.forget G.sep G.irr G.psi)

local notation "ψ" => G.psi.psi 1 _ stable
local notation "source" => powerClass G.forget G.sep G.irr G.psi
local notation "response" => residualSum G.forget G.sep G.irr G.psi

variable (terms : Raw) (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, let e := images (if r then 3 else 1) (if r then 1 else 3) i
      ins r i 0 j = SurfaceFrames.OneBlowup.request.restrictions e.1 j ∧
      ins r i 1 j = SurfaceFrames.OneBlowup.request.restrictions e.2 j)
    (u v : State)

include L hr hi

/-- The original first cotangent leaves the second mark unchanged. -/
theorem source_first (a b : ℕ) :
    source terms ins u v ![a + 1, b] - source terms ins u v ![a, b] * ψ 0 =
      response u v 0 1 a b := by
  have hd : (![a + 1, b] : Fin 2 → ℕ) = ![a, b] + Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hd, powerClass_walls terms ins u v L hr hi, powerClass_walls terms ins u v L hr hi,
    add_mul, add_sub_add_comm, powerWall_first G L, powerWall_first G L]
  rfl

/-- With the second cotangent increased the two arguments of the residual
are reversed. Their original positions still determine the two flags. -/
theorem source_second (a b : ℕ) :
    source terms ins u v ![a, b + 1] - source terms ins u v ![a, b] * ψ 1 =
      response v u 1 0 b a := by
  have hd : (![a, b + 1] : Fin 2 → ℕ) = ![a, b] + Pi.single 1 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hd, powerClass_walls terms ins u v L hr hi, powerClass_walls terms ins u v L hr hi,
    add_mul, add_sub_add_comm, powerWall_second G L, powerWall_second G L]
  rfl

variable (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include hL in
/-- Apply both original marked powers on the ordered localization sources
and stabilize term by term. The result equals calibrated transfer from
the primary at 2E for every pair of powers and arbitrary flat insertions. -/
theorem source_transfer (a b : ℕ) :
    source terms ins u v ![a, b] =
      transferFromPrimary G H allCalibration
        (pushClass G.forget G.sep G.irr G.psi terms ins) a b u v := by
  refine iterate_transfer G.psi (fun k l ↦ source terms ins u v ![k, l])
    (diagonalClass H) (primitiveClass G.forget G.sep G.psi H)
    (primaryTensor (fun i j ↦ pushClass G.forget G.sep G.irr G.psi terms ins
      (Pi.single i 1) (Pi.single j 1))) u v ?_ ?_ ?_ ?_ a b
  · rw [pushClass_tensor, show (![0, 0] : Fin 2 → ℕ) = 0 by funext i; fin_cases i <;> rfl]
    exact powerClass_zero terms ins u v L hr
  · intro k
    rw [source_first G L terms ins hr hi]
    exact residualSum_first L H hL u v k
  · intro l
    rw [source_second G L terms ins hr hi]
    exact residualSum_second L H hL u v l
  · intro k l
    rw [source_first G L terms ins hr hi, source_first G L terms ins hr hi]
    exact residualSum_mixed L H hL u v k l


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

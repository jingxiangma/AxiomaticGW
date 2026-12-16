/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorPairClass
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceDivisor

/-! # The elliptic pair tensor on the exceptional double

The two cotangent moments and the independent rational-tail projection
distinguish its fundamental part from the zero class. The remaining top
term is controlled by the loop contraction on the entire exceptional ray.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairStabilization (stable)
open EllipticPairClassDetection
open SmallQuantumGeneratorComparison (generator state)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (hc : DoubleColumns P) (ho : DoubleOffDiagonal R) (hw : WallTest R)
    (hz : ∀ j l, pairDivisor P R j l = 0)

include L ops hw

/-- The top integral vanishes on every pair of flat inputs. -/
theorem packet_integral (a : Fin 2 → Fin 4 → Coefficient) :
    G.integration.integrate 1 _ stable (f.flatTensor jet β double_mem 1 Z a) = 0 := by
  rw [f.flatTensor_apply, GiventalNovikovFrame.Certified.surfaceClass]
  generalize (fun s ↦ P.mulVec fun i ↦ NovikovSeries.C D₁ (a s i)) = inputs
  have h : inputs = ![inputs 0, inputs 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  apply mul_right_cancel₀ (by norm_num : (24 : Coefficient) ≠ 0)
  rw [zero_mul, SurfaceQuadratic.elliptic_integral X jet G L ops]
  exact contraction_zero jet hw _ _

include native detect hc ho hz

/-- The primary class has precisely one surviving ordered basis entry. -/
theorem packet_primary (j l : Fin 4) :
    f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1] =
      (if j = 2 ∧ l = 2 then (1 : Coefficient) else 0) • (1 : C.H 1 (Fin 2)) := by
  have D := EllipticPairClassicalComparison.Realization.of_operations G
  apply eq_of_tests L detect
  · rw [pair_residual f jet native ho L Z D, map_smul, residual_one, smul_zero]
  · have e : G.psi.monomial 1 _ stable ![2, 0] = G.psi.psi 1 _ stable 0 ^ 2 := by
      rw [show (![2, 0] : Fin 2 → ℕ) = Pi.single 0 2 by decide +kernel, G.psi.monomial_single]
    rw [e,
      pair_mul_psi_sq f jet native hc Z G.elliptic_one _ _ G.psi, smul_mul_assoc, one_mul]
  · rw [pair_divisor f jet L Z D, hz, smul_mul_assoc, one_mul, map_smul,
      G.integration.integrate_of_degree_ne 1 _ stable 1 _ (G.psi.psi_degree 1 _ stable _)
        (by decide), smul_zero]
  · rw [packet_integral f jet G L ops hw, map_smul,
      G.integration.integrate_of_degree_ne 1 _ stable 0 _ SetLike.GradedOne.one_mem (by decide),
      smul_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

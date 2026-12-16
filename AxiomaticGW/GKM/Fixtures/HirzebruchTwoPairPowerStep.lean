/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerDifference
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairCollect

/-! # A marked cotangent step on the exceptional double

Expand the ordered twenty placements at a single orientation. Eleven
contribute to the difference. The two cycle placements cancel before any
integration. The residual classes use the same label order as the input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary)

variable {C : StableCurveCohomology Coefficient}
variable {Z : StrataRealization C 1 (Fin 2)} {W : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z W)
    (L : Geometry G.forget G.sep G.irr G.psi)

local notation "ψ" => G.psi.psi 1 _ stable
local notation "wall" => powerWall G.forget G.sep G.irr G.psi
local notation "rest" => residual G.forget G.sep G.irr G.psi

variable (z : Coefficientˣ) (t : Coefficient) (p q : Fin 4)
    (A B : Fin 4 → Coefficient) (d : Fin 2 → ℕ)

include L

set_option maxHeartbeats 1500000 in
-- The finite sum expands both evaluations of every placement on this orientation.
/-- Increase the first power, keeping the other power on its original component. -/
theorem powerWall_first :
    wall z t p q A B (d + Pi.single 0 1) - wall z t p q A B d * ψ 0 =
      rest z t (A p) (A q) (B p) (B q) 0 1 (d 0) (d 1) := by
  have hn : (0 : Fin 2) ≠ 1 := by decide
  have hp : (pole z 0 : Coefficient) = (z : Coefficient)/2 := rfl
  rw [residual, ← collect_increment _ _ _ _ _ _ _ _ _ _ _ _ _ z.ne_zero]
  simp only [powerWall, Finset.sum_mul, ← Finset.sum_sub_distrib, smul_mul_assoc, ← smul_sub]
  simp only [powerStable, moving, images, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  simp only [bothPower_step L, splitPower_step, tailPower_step,
    middle_collision _ _ G L d 0 1 hn, center_difference L,
    kept_difference L _ z 1 d 0 hn, starRetainedPower_tip L, retained_eq_bothPower L,
    starTogetherPower_step, starDistinctPower_step _ _ _ _ d 0 1 hn,
    cyclePower_step, pointPower_step, erase_power d 0 1 hn, hn, ↓reduceIte,
    Matrix.cons_val_zero, hp, sub_self, zero_sub, zero_smul,
    smul_zero, zero_mul, add_zero, zero_add, add_mul, smul_mul_assoc, wallNumerator]
  ac_rfl

set_option maxHeartbeats 1500000 in
-- The finite sum expands both evaluations of every placement on this orientation.
/-- Increase the second power, keeping the other power on its original component. -/
theorem powerWall_second :
    wall z t p q A B (d + Pi.single 1 1) - wall z t p q A B d * ψ 1 =
      rest z t (B p) (B q) (A p) (A q) 1 0 (d 1) (d 0) := by
  have hn : (1 : Fin 2) ≠ 0 := by decide
  have hp : (pole z 0 : Coefficient) = (z : Coefficient)/2 := rfl
  rw [residual, ← collect_increment _ _ _ _ _ _ _ _ _ _ _ _ _ z.ne_zero]
  simp only [powerWall, Finset.sum_mul, ← Finset.sum_sub_distrib, smul_mul_assoc, ← smul_sub]
  simp only [powerStable, moving, images, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  simp only [bothPower_step L, splitPower_step, tailPower_step,
    middle_collision _ _ G L d 1 0 hn, center_difference L,
    kept_difference L _ z 0 d 1 hn, starRetainedPower_tip L, retained_eq_bothPower L,
    starTogetherPower_step, starDistinctPower_step _ _ _ _ d 1 0 hn,
    cyclePower_step, pointPower_step, erase_power d 1 0 hn, hn, ↓reduceIte,
    Matrix.cons_val_one, Matrix.cons_val_zero, hp, sub_self, zero_sub, zero_smul,
    smul_zero, zero_mul, add_zero, zero_add, add_mul, smul_mul_assoc, wallNumerator]
  ac_rfl


end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

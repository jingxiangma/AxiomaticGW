/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairReduction
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPacket

/-! # The six ordered cotangent moments on the exceptional double

Only the two exceptional insertions in total cotangent degree two survive.
The six cases are compared with the independent ordinary ancestor evaluator.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

set_option maxHeartbeats 4000000 in
-- The kernel checks the recursive evaluator on six powers times sixteen ordered basis pairs.
/-- Evaluate all ordered ancestor keys through the dimension of the two-marked curve. -/
theorem double_ancestor (r s : ℕ) (j l : Fin 4) (h : r + s ≤ 2) :
    ordinaryMoment β r s j l =
      if j = 2 ∧ l = 2 ∧ r + s = 2 then 1 / 24 else 0 := by
  have e : r ≤ 2 := by omega
  have e' : s ≤ 2 := by omega
  interval_cases r <;> interval_cases s <;> first
    | omega
    | fin_cases j <;> fin_cases l <;> decide +kernel

local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)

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

include native L ops detect hc ho hw hz

/-- The fundamental coefficient of the packet accounts for every ancestor moment at 2E. -/
theorem double_moments :
    Moments G.psi G.integration β (f.flatTensor jet β double_mem 1 Z) := by
  intro r s h j l
  have e := EllipticPairVolumes.integral _ _ _ _ L stable ![r, s] 0 (by decide)
  simp only [pow_zero, mul_one, EllipticPairVolumes.moment, Fin.sum_univ_two,
    Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_le, true_and, add_zero,
    show ¬(2 = 3) from by decide, false_and, if_false] at e
  rw [packet_primary f jet native G L ops detect hc ho hw hz, smul_mul_assoc,
    one_mul, map_smul, smul_eq_mul, e, double_ancestor r s j l h]
  have std (q : ℚ) := PrimitiveEllipticAllPowers.const_specializes q
  convert std (if j = 2 ∧ l = 2 ∧ r + s = 2 then 1 / 24 else 0) using 1
  by_cases h₁ : j = 2 ∧ l = 2 <;> by_cases h₂ : r + s = 2 <;>
    simp only [← and_assoc, h₁, h₂, and_self, false_and, and_false, if_true, if_false,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_div,
      Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

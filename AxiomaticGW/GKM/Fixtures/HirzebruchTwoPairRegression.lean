/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer
public import AxiomaticGW.Surfaces.GenusOneDescendants
import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
import AxiomaticGW.GKM.Fixtures.GeneratorClassical
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirstFan

/-! # Two exceptional divisors with one descendant power each

At twice the exceptional class on F₁ the uncut contribution is 1/24.
Each single primitive tail contributes 2/24 after raising the attaching
index. The term with two tails has vanishing integral. The result is
constant already over the equivariant coefficient field.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open SmallQuantumGeneratorComparison (state generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

/-- Independent evaluation of the ordered pair of first descendants at 2E. -/
theorem regression_ordinary :
    SurfaceGenusOne.queryValue?
      (⟨1, β, [⟨state X 2, 1⟩, ⟨state X 2, 1⟩]⟩ : SurfaceQuery X) = some (5 / 24) := by
  decide +kernel

local notation "E₁" => (Pi.single 2 (1 : Coefficient) : Fin 4 → Coefficient)
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)

variable {C : StableCurveCohomology Coefficient}

local notation "Primary" =>
  MultilinearMap Coefficient (fun _ : Fin 2 ↦ Fin 4 → Coefficient) (C.H 1 (Fin 2))

-- Raising the attachment multiplies an exceptional insertion by −1.
private theorem regression_class (P : PsiClasses C) (A₀ A₁ A₂ : Primary) :
    transferClass P allCalibration A₀ A₁ A₂ 1 1 E₁ E₁ =
      A₂ ![E₁, E₁] * P.monomial 1 _ stable ![1, 1] +
      -A₁ ![E₁, E₁] * P.monomial 1 _ stable ![0, 1] +
      -A₁ ![E₁, E₁] * P.monomial 1 _ stable ![1, 0] +
      A₀ ![E₁, E₁] * P.monomial 1 _ stable ![0, 0] := by
  have h (A : Primary) (a b : Coefficient) :
      A ![a • E₁, b • E₁] = (a * b) • A ![E₁, E₁] := by
    have e : ![a • E₁, b • E₁] =
        fun i : Fin 2 ↦ (![a, b] i) • (![E₁, E₁] i) := by
      funext i
      fin_cases i <;> rfl
    rw [e, A.map_smul_univ, Fin.prod_univ_two]
    rfl
  have hz := h A₀ 0 1
  have hz' := h A₀ 1 0
  have hn := h A₁ (-1) 1
  have hn' := h A₁ 1 (-1)
  have hp := h A₀ (-1) (-1)
  simp only [neg_smul, one_smul, zero_smul, mul_one, one_mul, mul_neg, neg_neg]
    at hz hz' hn hn' hp
  simp only [transferClass, EllipticPairIteration.calibrated, Finset.range_one,
    Finset.sum_singleton, allCalibration_eq 1 (by decide), first_double_tail,
    first_exceptional_tail, Pi.single_eq_same, LinearMap.zero_apply, neg_smul,
    one_smul, hz, hz', hn, hn', hp, zero_add]

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (hc : DoubleColumns P) (ho : DoubleOffDiagonal R) (hw : WallTest R)
    (hz : ∀ j l, pairDivisor P R j l = 0)

include native L hL ops detect hc ho hw hz

/-- The integral of the packet transfer before ordinary specialization. -/
theorem regression_integral :
    G.integration.integrate 1 _ stable (packetTransfer f jet Z G.psi (by decide)
      1 1 E₁ E₁) = 5 / 24 := by
  have ge : generator X 0 = ε := by decide +kernel
  have hb : generator X 0 ∈ (D₁).bounded 2 := ge.symm ▸ exceptional_mem
  have h₀ : G.integration.integrate 1 _ stable
      (f.flatTensor jet 0 zero_mem 1 Z ![E₁, E₁] * G.psi.monomial 1 _ stable ![0, 0]) = 0 := by
    rw [f.flatTensor_apply]
    change G.integration.integrate 1 _ stable
      (EllipticPairHodge.packetClass X f jet Z 0 zero_mem ![E₁, E₁] *
        G.psi.monomial 1 _ stable ![0, 0]) = 0
    rw [GeneratorProjection.packet_zero_class X 0 hb f jet native G L H hL ops detect]
    have e : (fun t ↦ (request X).restrictions *ᵥ (![E₁, E₁] t)) =
        ![(request X).restrictions.col 2, (request X).restrictions.col 2] := by
      funext i
      fin_cases i <;> exact Matrix.mulVec_single_one _ _
    rw [e, EllipticPairClassicalMoments.integral X L H hL]
    rfl
  have h₁ : f.flatTensor jet ε exceptional_mem 1 Z ![E₁, E₁] =
      EllipticPairHodge.classValue X G.forget G.sep G.psi H 0 2 2 0 0 := by
    rw [f.flatTensor_apply]
    have hv := GeneratorProjection.packet_fan_class X 0 hb f jet native G L H hL ops detect 2 2
    simpa only [ge, EllipticPairHodge.packetClass] using hv
  have h₂ := EllipticPairVolumes.integral _ _ _ _ L stable ![1, 1] 0 (by decide)
  simp only [pow_zero, mul_one, EllipticPairVolumes.moment, Fin.sum_univ_two,
    Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_le,
    true_and, add_zero, show ¬(2 = 3) from by decide, false_and, if_false] at h₂
  rw [packetTransfer, regression_class, map_add, map_add, map_add, h₀, h₁,
    packet_primary f jet native G L ops detect hc ho hw hz, if_pos ⟨rfl, rfl⟩, one_smul,
    one_mul, h₂, show (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 by funext i; fin_cases i <;> rfl,
    show (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 by funext i; fin_cases i <;> rfl,
    G.psi.monomial_single, G.psi.monomial_single, pow_one, pow_one, neg_mul, neg_mul,
    map_neg, map_neg, first_fan_linear L H hL, first_fan_linear L H hL]
  norm_num

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticContraction
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral

/-! # The unweighted elliptic integral at a retained generator

Inside the projected algebra the off-diagonal linear entries have zero
constant term. Their pairwise products therefore vanish even when the
original packet includes a multiple of another curve. The remaining
quadratic correction pairs with the two original restriction columns.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairQuadraticTrace (contraction reduce_contraction value)
open EllipticPairTopContraction (mass mass_eq)
open EllipticPairStabilization (stable)
open PrimitiveElliptic (linearMatrix linear_constant linear_coefficient)
open PrimitiveQuadraticLoop (quadratic quadratic_constant quadratic_coefficient)

variable (X : SurfaceTarget) (d : Direction X)

local notation "ρ" =>
  TrivSqZeroExt.map (LinearMap.proj d : (Direction X → Coefficient) →ₗ[Coefficient] Coefficient)
local notation "L₁" => (Matrix.map (linearMatrix X 0) ρ)
local notation "L₂" => (Matrix.map (quadratic X) ρ)
local notation "B" => (Matrix.map (PrimitiveNovikovWindow.forward X) ρ)

private theorem off_diagonal (i j k m : Index X) (h : i ≠ j) (h' : k ≠ m) :
    L₁ i j * L₁ k m = 0 := by
  apply TrivSqZeroExt.ext <;>
    simp only [Matrix.map_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_map, linear_constant, diagonal_apply_ne _ h, diagonal_apply_ne _ h',
      zero_mul, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, op_smul_eq_smul,
      zero_smul, add_zero]

private theorem on_diagonal (i : Index X) :
    2 * L₂ i i = L₁ i i ^ 2 := by
  rw [two_mul, pow_two]
  apply TrivSqZeroExt.ext
  · simp only [Matrix.map_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_map, quadratic_constant, linear_constant, diagonal_apply_eq]
    ring
  · simp only [Matrix.map_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_map, LinearMap.proj_apply, quadratic_coefficient, linear_coefficient,
      PrimitiveElliptic.linear_diagonal, Pi.zero_apply, zero_mul,
      PrimitiveTaylorTranslation.offDiagonal, if_true, smul_zero, add_zero]

private theorem entry (i k : Index X) (h : i ≠ k) :
    (L₂ i k + (12 * L₁ i i - L₁ k k) * L₁ i k).fst = 0 ∧
    (L₂ i k + (12 * L₁ i i - L₁ k k) * L₁ i k).snd =
      PrimitiveTaylorTranslation.offDiagonal X d 2 i k +
        12 * EllipticClassicalDiagonal.diagonal X i *
          PrimitiveLoopTranslation.offDiagonal X d i k := by
  simp only [Matrix.map_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, LinearMap.proj_apply,
    linear_constant, quadratic_constant, linear_coefficient, quadratic_coefficient,
    diagonal_apply_ne _ h, diagonal_apply_eq, mul_zero, zero_mul, op_smul_eq_smul,
    smul_eq_mul, add_zero, true_and, PrimitiveElliptic.linear, Matrix.add_apply,
    show TrivSqZeroExt.fst (12 : DualNumber Coefficient) = 12 from rfl]
  ring

private theorem contraction_generator (j l : Index X) :
    (contraction L₁ (L₂ - L₁ * L₁) (Matrix.col B j) (Matrix.col B l)).snd / 24 =
      value X d ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  rw [reduce_contraction _ _ _ (off_diagonal X d) _ (on_diagonal X d), value]
  simp only [TrivSqZeroExt.snd_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : i = k
  · subst k
    simp only [sub_self, mul_zero, TrivSqZeroExt.snd_zero]
  obtain ⟨hz, hc⟩ := entry X d i k h
  rw [TrivSqZeroExt.snd_mul, hz, zero_smul, zero_add, op_smul_eq_smul,
    smul_eq_mul, hc, mul_comm]
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, col_apply, Matrix.map_apply,
    TrivSqZeroExt.fst_map, PrimitiveBlowupPacket.forward_fst]

/-- Lift the rational stratum masses to the coefficient and generator projection. -/
local instance : Algebra ℚ (DualNumber Coefficient) := dualAlgebra Coefficient

private theorem extract_masses (a : Fin 19 → DualNumber Coefficient) :
    (∑ r, (a r).snd * EllipticPairTopVolumes.volume r) =
      (∑ r, algebraMap ℚ (DualNumber Coefficient) (mass r) * a r).snd / 24 := by
  rw [eq_div_iff (by norm_num : (24 : Coefficient) ≠ 0), Finset.sum_mul,
    TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ = (TrivSqZeroExt.inl (algebraMap ℚ Coefficient (mass r)) * a r).snd
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    smul_zero, add_zero, smul_eq_mul, mass_eq]
  ring

variable {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)

include native L ops in
/-- At any native generator the integrated primary pair is the oriented
quadratic trace. The certificate checks the entire ambient energy window. -/
theorem packet_pair_integral (j l : Index X) :
    G.integration.integrate 1 _ stable
      (EllipticPairHodge.packetClass X f jet Z (generator X d) hb ![Pi.single j 1, Pi.single l 1]) =
      value X d ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  rw [packetClass X d hb f jet, EllipticPairTopIntegral.integrate_graph_map G L ops,
    extract_masses, quadratic_contraction, native.linear, native.second, native.basis]
  exact contraction_generator X d j l

end AxiomaticGW.GKM.GeneratorProjection

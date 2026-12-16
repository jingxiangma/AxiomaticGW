/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorClassical
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairReduction
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
import AxiomaticGW.GKM.Fixtures.EllipticClassicalReplay

/-! # Ordinary limit of the two-marked elliptic ancestors at class zero

Two restricted basis states multiply in the certified surface algebra.
After expanding the complete product in that basis the one-marked
Hodge and cotangent traces have regular limits. Compare these limits
with the six independently evaluated ordered ancestor moments on F₁.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open SmallQuantumGeneratorComparison (generator)
open EllipticClassicalReplay (primary cotangent)
open EllipticClassicalReplay.OneBlowup (ordinary specializes primary_accepted cotangent_accepted)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "R₀" => StateSpaceCertificate.Request.restrictions (request X)

private def classicalLimit (j l : Fin 4) (m : ℕ) : ℚ :=
  if m = 1 then ∑ i, (request X).ordinaryProducts j l i * ordinary 0 i
  else if m = 2 then ∑ i, (request X).ordinaryProducts j l i * ordinary 1 i
  else 0

private theorem primary_product (v : Fin 4 → Coefficient) :
    primary X ((R₀) *ᵥ v) = ∑ i, v i * primary X ((R₀).col i) := by
  simp only [primary, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.col_apply,
    Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cotangent_product (v : Fin 4 → Coefficient) :
    cotangent X ((R₀) *ᵥ v) = ∑ i, v i * cotangent X ((R₀).col i) := by
  simp only [cotangent, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.col_apply,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem value_limit (j l : Fin 4) (m : ℕ) :
    Specializes (EllipticPairClassicalMoments.value X ((R₀).col j) ((R₀).col l) m)
      (classicalLimit j l m) := by
  have hr := (accepted X).products_eq j l
  rw [(accepted X).restrictions_eq] at hr
  rw [EllipticPairClassicalMoments.value, classicalLimit, ← hr]
  split_ifs
  · rw [primary_product]
    simp only [primary_accepted]
    exact Specializes.sum _ _ _ fun i _ ↦
      ((accepted X).products_specialize j l i).mul (specializes 0 i)
  · rw [cotangent_product]
    simp only [cotangent_accepted]
    exact Specializes.sum _ _ _ fun i _ ↦
      ((accepted X).products_specialize j l i).mul (specializes 1 i)
  · simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl

private theorem ordinary_limit (r s : ℕ) (hrs : r + s ≤ 2) :
    ∀ j l, ordinaryMoment 0 r s j l = classicalLimit j l (r + s) := by
  have cases : r = 0 ∧ s = 0 ∨ r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0 ∨
      r = 0 ∧ s = 2 ∨ r = 1 ∧ s = 1 ∨ r = 2 ∧ s = 0 := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)

include native L hL ops detect in
/-- The six classical ancestor moments of the supplied jet specialize to
the ordinary genus-one evaluator at the same ordered labels and powers. -/
theorem zero_specializes :
    Moments G.psi G.integration 0 (f.flatTensor jet 0 zero_mem 1 Z) := by
  intro r s hrs j l
  have hb : generator X 0 ∈ (D₁).bounded 2 := by
    rw [show generator X 0 = ![1, 0] by decide +kernel]
    exact exceptional_mem
  rw [f.flatTensor_apply]
  change Specializes (G.integration.integrate 1 _ stable
    (EllipticPairHodge.packetClass X f jet Z 0 zero_mem ![Pi.single j 1, Pi.single l 1] *
      G.psi.monomial 1 _ stable ![r, s])) _
  rw [GeneratorProjection.packet_zero_class X 0 hb f jet native G L H hL ops detect]
  have e : (fun t ↦ (R₀) *ᵥ (![Pi.single j 1, Pi.single l 1] t)) =
      ![(R₀).col j, (R₀).col l] := by
    funext i
    fin_cases i
    · exact mulVec_single_one (R₀) j
    · exact mulVec_single_one (R₀) l
  rw [e, EllipticPairClassicalMoments.integral X L H hL, ordinary_limit r s hrs]
  exact value_limit j l (r + s)

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

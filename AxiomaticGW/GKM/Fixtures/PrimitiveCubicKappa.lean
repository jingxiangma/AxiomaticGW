/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicVertexVariation
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
import AxiomaticGW.GKM.GiventalQuadraticTranslation

/-! # A distinguished kappa insertion in the cubic packet

The tangent of the ordered translation sum removes one copy of a supported
kappa class and weights the remaining classical coefficient by the pure Taylor
row sum. Repeated factors already carry the factorial of the forgotten marks.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicKappa

open EquivariantCoefficients
open PrimitiveNovikovWindow (count)
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicVertexVariation (jet row variation)
open EllipticClassicalDiagonal (diagonal)
open GiventalGraphAction (translation translation_zero translation_single_one kappaDegree)


/-- Use the same rational constants as the projected translation jet. -/
local instance : Algebra ℚ (DualNumber Coefficient) := GeneratorProjection.dualAlgebra Coefficient

variable (X : SurfaceTarget) (d : Fin (count X)) (i : Index X)

local notation "C" => GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation X)
local notation "b" => diagonal X i

private theorem square :
    variation X d i (Finsupp.single 1 2) = b * row X d i 1 := by
  have h := congrArg TrivSqZeroExt.snd (GiventalGraphAction.translation_square (jet X d) i)
  rw [two_mul, TrivSqZeroExt.snd_add, sq, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
    smul_eq_mul] at h
  change variation X d i _ + variation X d i _ = b * row X d i 1 + b * row X d i 1 at h
  linear_combination h / 2

private theorem merged :
    variation X d i (Finsupp.single 2 1) = row X d i 2 := by
  have h := congrArg TrivSqZeroExt.snd
    (PrimitiveNovikovWindow.QuadraticContraction.translated_pair 1 1
      (by rw [mul_one, one_add_one_eq_two]) (jet X d) i)
  rw [one_mul, one_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, sq,
    TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul] at h
  change variation X d i _ + variation X d i (Finsupp.single 1 2) =
    row X d i 2 - b * row X d i 1 + (b * row X d i 1 + b * row X d i 1) at h
  rw [square] at h
  linear_combination h

private theorem lower (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 2) :
    variation X d i κ =
      ∑ r ∈ κ.support, row X d i r * translation C i (κ - Finsupp.single r 1) := by
  rcases EllipticPairTopFactors.kappa_profiles κ hκ with rfl | rfl | rfl | rfl
  · rw [variation, translation_zero, TrivSqZeroExt.snd_one, Finsupp.support_zero, Finset.sum_empty]
  · rw [variation, translation_single_one, Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, tsub_self, translation_zero, mul_one]
    rfl
  · rw [square, Finsupp.support_single _ (by decide), Finset.sum_singleton,
      ← Finsupp.single_tsub, show (2 : ℕ) - 1 = 1 from rfl, translation_single_one, mul_comm]
    exact congrArg (row X d i 1 * ·) (ClassicalBernoulliLoop.translation_coefficients X i).2.2.symm
  · rw [merged, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      tsub_self, translation_zero, mul_one]
    rfl

private theorem cubic :
    variation X d i (Finsupp.single 3 1) = row X d i 3 ∧
    variation X d i (Finsupp.single 1 1 + Finsupp.single 2 1) = b * row X d i 2 ∧
    variation X d i (Finsupp.single 1 3) = b ^ 2 / 2 * row X d i 1 := by
  obtain ⟨single, pair, cube⟩ := UnmarkedGenusTwoFactors.cubic_coefficients (jet X d) i
  have sixth : algebraMap ℚ (DualNumber Coefficient) (6 : ℚ)⁻¹ =
      TrivSqZeroExt.inl (algebraMap ℚ Coefficient (6 : ℚ)⁻¹) := rfl
  have two : (2 : DualNumber Coefficient) = TrivSqZeroExt.inl (2 : Coefficient) := rfl
  have three : (3 : DualNumber Coefficient) = TrivSqZeroExt.inl (3 : Coefficient) := rfl
  simp only [variation, single, pair, cube, two, three, sixth, pow_succ, pow_zero, one_mul,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, op_smul_eq_smul, smul_eq_mul,
    map_inv₀, map_ofNat, jet, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
  exact ⟨by ring, by ring, by ring⟩

/-- Removing one copy of each supported index gives the coefficient of the
pure Taylor insertion times the Bernoulli translation on the remaining monomial.
The sum is over distinct indices, including for the square and cube of κ₁. -/
theorem variation_eq (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 3) :
    variation X d i κ =
      ∑ r ∈ κ.support, row X d i r * translation C i (κ - Finsupp.single r 1) := by
  rcases Nat.lt_or_eq_of_le hκ with h | h
  · exact lower X d i κ (by omega)
  obtain ⟨single, pair, cube⟩ := cubic X d i
  have h₂ (a : ℕ+) (n : ℕ) : kappaDegree (Finsupp.single a n) = (a : ℕ) * n :=
    Finsupp.sum_single_index (Nat.mul_zero _)
  rcases UnmarkedGenusTwoFactors.cubic_profiles κ h with rfl | rfl | rfl
  · rw [single, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      tsub_self, translation_zero, mul_one]
    rfl
  · rw [pair, Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero,
      Finsupp.support_single _ one_ne_zero, Finset.singleton_union, Finset.sum_insert (by decide),
      Finset.sum_singleton, add_tsub_cancel_left, add_tsub_cancel_right,
      UnmarkedGenusTwoFactors.translation_eq X i _ (by rw [h₂]; decide),
      translation_single_one, GiventalJet.vectorCoeff,
      (ClassicalBernoulliLoop.translation_coefficients X i).2.2]
    simp +decide only [Finsupp.single_apply, ↓reduceIte, GenusTwoClassicalCubic.vertex,
      mul_zero, zero_add]
    exact mul_comm _ _
  · rw [cube, Finsupp.support_single _ (by decide), Finset.sum_singleton,
      ← Finsupp.single_tsub, show (3 : ℕ) - 1 = 2 from rfl,
      UnmarkedGenusTwoFactors.translation_eq X i _ (by rw [h₂]; decide), mul_comm]
    simp +decide only [Finsupp.single_apply, ↓reduceIte, GenusTwoClassicalCubic.vertex]
    rfl

end AxiomaticGW.GKM.PrimitiveCubicKappa

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirstOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirstFan
public import AxiomaticGW.GKM.Fixtures.GeneratorPairClass

/-! # Ordinary specialization of the two-marked exceptional generator

The equivariant moment at total power two need not be constant. Take the
ordinary limit only after adding the two orientations, then compare it
to the independent ordinary ancestor at the same insertion labels.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairHodge (classValue)
open GenusOnePsi (stableArity)
open PrimitiveEllipticAllPowers (const_specializes)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

private theorem mixed_limit : Specializes (2 * (x + y) / 24) 0 := by
  have hx : Specializes x 0 := by
    simpa only [embed_X_zero, atZero, MvPolynomial.eval₂Hom_X', Pi.zero_apply] using
      specializes_of_eq_polynomial (MvPolynomial.X 0) rfl
  have hy : Specializes y 0 := by
    simpa only [embed_X_one, atZero, MvPolynomial.eval₂Hom_X', Pi.zero_apply] using
      specializes_of_eq_polynomial (MvPolynomial.X 1) rfl
  rw [show 2 * (x + y) / 24 = 2 / 24 * (x + y) by ring]
  simpa only [Rat.cast_div, Rat.cast_ofNat, zero_add, mul_zero] using
    (const_specializes (2 / 24)).mul (hx.add hy)

section Fan

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N P)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

include L hL

/-- The six ordered cotangent profiles agree with ordinary reconstruction
on every pair of input states in the original basis. -/
theorem first_specializes (j l : Fin 4) (r s : ℕ) (hrs : r + s ≤ 2) :
    Specializes (I.integrate 1 _ stable
      (classValue X U F P H 0 j l 0 0 * P.monomial 1 _ stable ![r, s]))
      (ordinaryMoment ε r s j l) := by
  have hz : EquivariantCoefficients.Specializes 0 0 := by
    simpa only [Rat.cast_zero] using const_specializes 0
  rw [first_ordinary r s hrs]
  rcases show (r = 0 ∧ s = 0) ∨ r + s = 1 ∨ r + s = 2 by omega with ⟨rfl, rfl⟩ | h | h
  · rw [show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by funext i; fin_cases i <;> rfl,
      P.monomial_zero, mul_one, first_fan_bare L H hL]
    exact hz
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, (![r, s] : Fin 2 → ℕ) = Pi.single i 1 := by
      rcases show (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
      · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
    rw [hi, P.monomial_single, pow_one, first_fan_linear L H hL, h]
    simp only [firstValue, Nat.reduceEqDiff, true_and, false_and, if_false]
    split
    · simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using const_specializes (-2/24)
    · exact hz
  · rw [first_fan_top L H j l r s h, h]
    simp only [firstValue, Nat.reduceEqDiff, true_and, false_and, if_false]
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      simpa +decide using mixed_limit
    split
    · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using const_specializes (1/24)
    · exact hz

/-- Any primary tensor realizing this fan has the six ordinary moments. -/
theorem first_moments_of_class
    (A : MultilinearMap Coefficient (fun _ : Fin 2 ↦ Fin 4 → Coefficient) (C.H 1 (Fin 2)))
    (hA : ∀ j l, A ![Pi.single j 1, Pi.single l 1] = classValue X U F P H 0 j l 0 0) :
    Moments P I ε A := by
  intro r s hrs j l
  rw [hA]
  exact first_specializes L H hL j l r s hrs

end Fan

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
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = G.psi.psi 1 _ stableArity 0)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)

include native L hL ops detect in
/-- The exceptional coefficient of the submitted packet realizes the same
moments via its checked generator restriction and the geometric comparison. -/
theorem first_moments :
    Moments G.psi G.integration ε (f.flatTensor jet ε exceptional_mem 1 Z) := by
  apply first_moments_of_class L H hL
  intro j l
  rw [f.flatTensor_apply]
  have e : SmallQuantumGeneratorComparison.generator X 0 = ε := by decide +kernel
  have hv := GeneratorProjection.packet_fan_class X 0 (e.symm ▸ exceptional_mem)
    f jet native G L H hL ops detect j l
  simpa only [e, EllipticPairHodge.packetClass] using hv

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

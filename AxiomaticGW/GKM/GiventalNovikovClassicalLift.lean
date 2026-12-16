/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovJet

/-! # Classical certification at energy zero

The zero curve has just the splitting `(0, 0)`. On this window the two
Novikov convolutions reduce to the classical jet identities. -/

public section
namespace AxiomaticGW.GKM.GiventalNovikovJet

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Field K]
    [Fintype ι] [DecidableEq ι] (D : EffectiveCurveMonoid B)

/-- Converse to `Certified.classical` at energy zero. Higher curve coefficients
of the submitted series are immaterial on this window. -/
theorem Certified.of_classical {N : ℕ} {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {euler : ι → K} (hg : ∀ i, g i 0 = (euler i)⁻¹) (hh : ∀ i, h i 0 = euler i)
    (J : GiventalJet.Certified N euler (fun n i j ↦ R n i j 0) (fun n i ↦ T n i 0)) :
    Certified D 0 N g h R T := by
  have hz (β : B) (hb : β ∈ D.bounded 0) : β = 0 :=
    (D.energy_eq_zero_iff β).mp (Nat.eq_zero_of_le_zero ((D.mem_bounded 0 β).mp hb))
  constructor
  · intro β hb i
    rw [hz β hb]
    simp only [productCoeff, D.splittings_zero, Finset.sum_singleton, hg, hh,
      inv_mul_cancel₀ (J.euler_ne i), if_true]
  · intro β hb i j
    rw [hz β hb]
    simpa only [Matrix.one_apply, true_and] using congrFun (congrFun J.normalized i) j
  · intro n β hb i j
    rw [hz β hb]
    simpa only [gramCoeff, GiventalJet.gramCoeff, productCoeff, D.splittings_zero,
      Finset.sum_singleton, hg, mul_assoc] using J.symplectic n i j
  · intro n β hb i
    rw [hz β hb]
    have hc := J.flatUnit n i
    cases hn : n.val <;>
      simpa only [hn, translationRhs, GiventalJet.translationRhs, translationCoeff,
        GiventalJet.translationCoeff, productCoeff, D.splittings_zero, Finset.sum_singleton,
        and_true] using hc

end AxiomaticGW.GKM.GiventalNovikovJet

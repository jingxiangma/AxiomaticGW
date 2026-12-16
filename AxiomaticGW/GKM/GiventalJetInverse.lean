/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalJet
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The canonical inverse-loop unit translation

A matrix of formal power series with identity constant term is invertible.
Consequently every normalized symplectic jet determines a flat-unit translation,
even if its zero extension fails to preserve the metric at higher orders.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalJet

open Matrix PowerSeries

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A normalized matrix of formal series has a unit determinant. -/
theorem isUnit_det {K : Type*} [CommRing K] (F : Matrix ι ι (PowerSeries K))
    (h : matrixCoeff F 0 = 1) : IsUnit F.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have h0 : F.map constantCoeff = 1 := by
    funext i j
    simpa only [matrixCoeff, coeff_zero_eq_constantCoeff_apply, Matrix.map_apply]
      using congrFun (congrFun h i) j
  change IsUnit (F.map constantCoeff).det
  rw [h0, Matrix.det_one]
  exact isUnit_one

/-- The flat-unit insertion reconstructed from the inverse loop in the idempotent basis. -/
noncomputable def unitTranslation (F : Matrix ι ι (PowerSeries K)) : ι → PowerSeries K :=
  (X : PowerSeries K) • (1 - F⁻¹ *ᵥ 1)

/-- The canonical insertion satisfies the exact unit equation of formal series. -/
theorem unitTranslation_eq (F : Matrix ι ι (PowerSeries K)) (h : matrixCoeff F 0 = 1) (i : ι) :
    (F *ᵥ unitTranslation F) i = X * ((F *ᵥ 1) i - 1) := by
  rw [unitTranslation, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det F h), Matrix.one_mulVec]
  rfl

/-- Any submitted symplectic jet with identity constant term admits the canonical translation.
Only the symplectic coefficients through the submitted order are required. -/
theorem with_unitTranslation (N : ℕ) (euler : ι → K) (F : Matrix ι ι (PowerSeries K))
    (he : ∀ i, euler i ≠ 0) (hR : matrixCoeff F 0 = 1)
    (hg : ∀ n : Fin (N + 1), ∀ i j, gramCoeff euler (matrixCoeff F) n i j =
      if n.val = 0 ∧ i = j then (euler i)⁻¹ else 0) :
    Certified N euler (matrixCoeff F) (vectorCoeff (unitTranslation F)) where
  euler_ne := he
  normalized := hR
  symplectic := hg
  flatUnit n i := by
    rw [← coeff_translation, ← coeff_translationRhs, unitTranslation_eq F hR]

/-- The checked translation is exactly the jet of the inverse-loop insertion for every choice
of extension of the submitted matrix beyond degree `N`. -/
theorem Certified.translation_eq_inverse {N : ℕ} {euler : ι → K}
    {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K} (h : Certified N euler R T)
    (F : Matrix ι ι (PowerSeries K)) (hF : ∀ n ≤ N, matrixCoeff F n = R n)
    (n : Fin (N + 2)) : T n = vectorCoeff (unitTranslation F) n := by
  have h' : Certified N euler (matrixCoeff F) T := h.of_agree hF (fun _ _ ↦ rfl)
  exact h'.translation_unique (with_unitTranslation N euler F h'.euler_ne h'.normalized
    h'.symplectic) n

end AxiomaticGW.GKM.GiventalJet

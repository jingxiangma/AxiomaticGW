/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovGraphAction
public import AxiomaticGW.GKM.GiventalNovikovInverse

/-! # The unit leg and translation over a finite-energy Novikov ring

The flat-unit equation gives the translation as the shifted difference between the unit
and its inverse-loop image. The last translation coefficient uses only the last checked
inverse-leg coefficient, even when the coefficient ring contains nilpotents.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalUnitTranslation

open Matrix PowerSeries GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction

private theorem mulVec_congr {A ι : Type*} [CommRing A] [Fintype ι]
    (F : Matrix ι ι (PowerSeries A)) {u v : ι → PowerSeries A} (n : ℕ)
    (huv : ∀ d ≤ n, ∀ j, coeff d (u j) = coeff d (v j)) (i : ι) :
    coeff n ((F *ᵥ u) i) = coeff n ((F *ᵥ v) i) := by
  simp only [GiventalJet.coeff_translation, GiventalJet.translationCoeff, GiventalJet.vectorCoeff]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  rw [huv _ (Nat.sub_le _ _) j]

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
  {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K}

/-- Each positive-order translation is the unit coefficient minus the row sum of the
preceding inverse-leg coefficient in the finite-energy quotient. -/
theorem translation_add_inverseLeg (c : Certified D E N g h R T) (p : ℕ) (hp : p ≤ N) (i : ι) :
    project D E (T (p + 1) i) + ∑ j, inverseLeg D E g h R p i j = if p = 0 then 1 else 0 := by
  let π := PowerSeries.map (project (K := K) D E)
  let F := (GiventalJet.Certified.matrixSeries R).map π
  let t := π ∘ GiventalJet.Certified.vectorSeries T
  have hF (n : ℕ) : GiventalJet.matrixCoeff F n = (R n).map (project D E) := by
    funext j k
    simp only [F, π, GiventalJet.matrixCoeff, Matrix.map_apply, PowerSeries.coeff_map,
      GiventalJet.Certified.matrixSeries, coeff_mk]
  have hu := GiventalJet.isUnit_det F ((hF 0).trans (normalized c))
  let z := (X : PowerSeries (Coefficients D K E))
  let v := z • (1 - F⁻¹ *ᵥ 1)
  have hv : F *ᵥ v = z • (F *ᵥ 1 - 1) := by
    rw [show v = z • (1 - F⁻¹ *ᵥ 1) from rfl, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h1 : π ∘ (1 : ι → PowerSeries (NovikovSeries D K)) = 1 := funext fun _ ↦ map_one π
  have htr (d : ℕ) (hd : d ≤ p + 1) (j : ι) :
      coeff d ((F *ᵥ t) j) = coeff d ((F *ᵥ v) j) := by
    have hj := congrArg (Polynomial.coeff · d) (c.quotient_laws.2.2.2 j)
    have hd' : d < N + 2 := by omega
    simp only [projectedTrunc, coeff_trunc, if_pos hd'] at hj
    change coeff d (π _) = coeff d (π _) at hj
    rw [RingHom.map_mulVec, map_mul, map_sub, RingHom.map_mulVec, map_one, h1] at hj
    rw [hv]
    simpa only [π, PowerSeries.map_X, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      using hj
  have ht := mulVec_congr F⁻¹ (p + 1) htr i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec, Matrix.one_mulVec] at ht
  change coeff (p + 1) (π _) = coeff (p + 1) (X * (1 - (F⁻¹ *ᵥ 1) i)) at ht
  simp only [π, PowerSeries.coeff_map, GiventalJet.Certified.vectorSeries, coeff_mk,
    coeff_succ_X_mul, map_sub, PowerSeries.coeff_one, Matrix.mulVec, dotProduct, Pi.one_apply,
    mul_one, map_sum] at ht
  rw [ht]
  simp only [inverseLeg_eq_inverse c F (fun n _ ↦ hF n) p hp, sub_add_cancel]

/-- The graph leg with a unit insertion cancels the translated insertion in every positive
checked cotangent degree. Its degree-zero sum recovers the unit. -/
theorem unit_leg [Algebra ℚ K] (c : Certified D E N g h R T) (p : ℕ) (hp : p ≤ N) (i : ι) :
    project D E (T (p + 1) i) + (factors c).leg p i 1 = if p = 0 then 1 else 0 := by
  simpa only [factors, Pi.one_apply, map_one, mul_one] using
    translation_add_inverseLeg c p hp i

/-- Through degree `N+1`, the submitted translation equals `z(1−F⁻¹1)` for every formal
extension `F` of the submitted matrix through degree `N`. -/
theorem translation_eq_inverse (c : Certified D E N g h R T)
    (F : Matrix ι ι (PowerSeries (Coefficients D K E)))
    (hF : ∀ n ≤ N, GiventalJet.matrixCoeff F n = (R n).map (project D E))
    (n : Fin (N + 2)) (i : ι) :
    project D E (T n i) = coeff n (X * (1 - (F⁻¹ *ᵥ 1) i)) := by
  obtain ⟨n, hn⟩ := n
  cases n with
  | zero =>
    change project D E (T 0 i) = coeff 0 _
    rw [coeff_zero_X_mul, ← map_zero (project D E)]
    exact (quotient_eq_iff D E _ _).mpr (c.translation_zero i)
  | succ p =>
    have hp : p ≤ N := by omega
    have eq := translation_add_inverseLeg c p hp i
    simp only [inverseLeg_eq_inverse c F hF p hp] at eq
    simpa only [coeff_succ_X_mul, map_sub, PowerSeries.coeff_one, Matrix.mulVec, dotProduct,
      Pi.one_apply, mul_one, map_sum] using eq_sub_of_add_eq eq

end AxiomaticGW.GKM.GiventalUnitTranslation

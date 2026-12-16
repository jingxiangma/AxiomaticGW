/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovJet

/-! # Precision of a positive Novikov jet

Each coefficient uses only lower-energy effective classes. The matrix entry at
power `N + 1` in the last flat-unit equation multiplies the zero constant
translation through the entire submitted energy range.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNovikovJet

open Matrix
open GiventalJet (matrixCoeff vectorCoeff)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
variable {D : EffectiveCurveMonoid B} [Fintype ι] [DecidableEq ι] {E N : ℕ}

omit [DecidableEq B] in
/-- A full effective splitting stays in the same energy window on both factors. -/
theorem split_bounded {β : B} (hβ : β ∈ D.bounded E) (s : B × B) (hs : s ∈ D.splittings β) :
    s.1 ∈ D.bounded E ∧ s.2 ∈ D.bounded E := by
  have ht := congrArg D.energy ((D.mem_splittings s.1 s.2 β).mp hs)
  rw [map_add] at ht
  simp only [D.mem_bounded] at hβ ⊢
  omega

omit [DecidableEq B] in
private theorem product_agree {f f' g g' : NovikovSeries D K}
    (hf : ∀ β ∈ D.bounded E, f β = f' β) (hg : ∀ β ∈ D.bounded E, g β = g' β)
    (β : B) (hβ : β ∈ D.bounded E) : productCoeff D f g β = productCoeff D f' g' β := by
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h₁, h₂⟩ := split_bounded hβ s hs
  rw [hf s.1 h₁, hg s.2 h₂]

namespace Certified
variable {g h : ι → NovikovSeries D K}
  {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

/-- All four quotient identities of an accepted coefficient table, with its canonical
formal extensions in the loop parameter. -/
theorem quotient_laws (c : Certified D E N g h R T) :
    (∀ i, Ideal.Quotient.mk (energyIdeal D E) (g i * h i) = 1) ∧
      (∀ i j, Ideal.Quotient.mk (energyIdeal D E) (R 0 i j) =
        Ideal.Quotient.mk (energyIdeal D E) ((1 : Matrix ι ι (NovikovSeries D K)) i j)) ∧
      (∀ i j, projectedTrunc D E (N + 1)
        ((((GiventalJet.Certified.matrixSeries R).map PowerSeries.evalNegHom).transpose *
          metric D g * GiventalJet.Certified.matrixSeries R) i j) =
        projectedTrunc D E (N + 1) (metric D g i j)) ∧
      (∀ i, projectedTrunc D E (N + 2)
          ((GiventalJet.Certified.matrixSeries R *ᵥ GiventalJet.Certified.vectorSeries T) i) =
        projectedTrunc D E (N + 2) (PowerSeries.X *
          ((GiventalJet.Certified.matrixSeries R *ᵥ 1) i - 1))) := by
  let F := GiventalJet.Certified.matrixSeries R
  let t := GiventalJet.Certified.vectorSeries T
  have hR : matrixCoeff F = R := by funext n j k; exact PowerSeries.coeff_mk _ _
  have hT : vectorCoeff t = T := by funext n j; exact PowerSeries.coeff_mk _ _
  have c' : Certified D E N g h (matrixCoeff F) (vectorCoeff t) := by rwa [hR, hT]
  have hs := (certified_iff_quotient D E N g h F t).mp c'
  refine ⟨hs.1, ?_, hs.2.2⟩
  intro i j
  rw [← hR]
  exact hs.2.1 i j

/-- The constant translation is zero at every available curve class. -/
theorem translation_zero (c : Certified D E N g h R T) (i : ι) :
    ∀ β ∈ D.bounded E, T 0 i β = 0 := by
  let π := Ideal.Quotient.mk (energyIdeal (K := K) D E)
  have hn := c.quotient_laws.2.1
  have norm : (R 0).map π = 1 := by
    funext j k
    rw [Matrix.map_apply, show π (R 0 j k) = π ((1 : Matrix ι ι (NovikovSeries D K)) j k)
      from hn j k, Matrix.one_apply]
    split <;> simp only [Matrix.one_apply, *, if_true, if_false, map_zero, map_one]
  have ht : π ((R 0 *ᵥ T 0) i) = π 0 := by
    apply (quotient_eq_iff D E _ _).mpr
    intro β hβ
    change NovikovSeries.coeff D β (∑ j, R 0 i j * T 0 j) = 0
    rw [map_sum]
    have hr := c.flatUnit ⟨0, by omega⟩ β hβ i
    simpa only [translationCoeff, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, productCoeff_eq, translationRhs] using hr
  have hv : π (T 0 i) = π 0 := by
    calc
      _ = ((R 0).map π *ᵥ (fun j ↦ π (T 0 j))) i := by rw [norm, Matrix.one_mulVec]
      _ = π ((R 0 *ᵥ T 0) i) := by simp only [Matrix.mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply]
      _ = _ := ht
  exact (quotient_eq_iff D E (T 0 i) 0).mp hv

/-- Changing any coefficients outside the finite packet preserves acceptance. The energy
bound always applies to full effective classes, including in the moving metric. -/
theorem of_agree (c : Certified D E N g h R T) {g' h' : ι → NovikovSeries D K}
    {S : ℕ → Matrix ι ι (NovikovSeries D K)} {U : ℕ → ι → NovikovSeries D K}
    (hg : ∀ i β, β ∈ D.bounded E → g' i β = g i β)
    (hh : ∀ i β, β ∈ D.bounded E → h' i β = h i β)
    (hR : ∀ n ≤ N, ∀ i j β, β ∈ D.bounded E → S n i j β = R n i j β)
    (hT : ∀ n ≤ N + 1, ∀ i β, β ∈ D.bounded E → U n i β = T n i β) :
    Certified D E N g' h' S U := by
  refine ⟨fun β hβ i ↦ (product_agree (hg i) (hh i) β hβ).trans (c.inverseMetric β hβ i),
    fun β hβ i j ↦ (hR 0 (Nat.zero_le _) i j β hβ).trans (c.normalized β hβ i j), ?_, ?_⟩
  · intro n β hβ i j
    rw [hg i β hβ, ← c.symplectic n β hβ i j]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hn := n.isLt
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨h₁, h₂⟩ := split_bounded hβ s hs
    rw [product_agree (hR a (by omega) k i) (hg k) s.1 h₁,
      hR (n - a) (by omega) k j s.2 h₂]
  · intro n β hβ i
    have hn := n.isLt
    have eqT : translationCoeff D S U n β i = translationCoeff D R T n β i := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      apply Finset.sum_congr rfl
      intro j _
      by_cases haN : a ≤ N
      · exact product_agree (hR a haN i j) (hT (n - a) (by omega) j) β hβ
      · have h₀ : n - a = 0 := by omega
        rw [h₀]
        apply Finset.sum_congr rfl
        intro s hs
        have h₂ := (split_bounded hβ s hs).2
        rw [hT 0 (Nat.zero_le _) j s.2 h₂, c.translation_zero j s.2 h₂, mul_zero, mul_zero]
    rw [eqT, c.flatUnit n β hβ i]
    cases hm : n.val with
    | zero => rfl
    | succ m =>
      change (∑ j, R m i j β) - _ = (∑ j, S m i j β) - _
      exact congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ (hR m (by omega) i j β hβ).symm)

end Certified
end AxiomaticGW.GKM.GiventalNovikovJet

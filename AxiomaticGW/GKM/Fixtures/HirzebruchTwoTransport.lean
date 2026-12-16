/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Coefficients.Novikov
public import AxiomaticGW.GKM.EquivariantCoefficients
public import AxiomaticGW.Surfaces.CurveClasses
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Uniqueness of normalized transport on the energy-two window of F₁

At a positive curve class the diagonal of the next equation fixes the
current diagonal. The off-diagonal entries use the simple spectrum at
curve zero. All other splittings use lower energy, including the internal
exceptional splitting at twice the exceptional class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoTransport

open EquivariantCoefficients

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "Mat" => Matrix (Fin 4) (Fin 4) (NovikovSeries D Coefficient)

variable (H : Fin 4 → Fin 4 → (X).Curve → Coefficient)
    (eigen : Fin 4 → (X).Curve → Coefficient) (R R' : ℕ → Mat)

/-- The coefficient of δR − HR + R diag(H) in the moving frame. -/
def covariant (k : ℕ) (i j : Fin 4) (b : (X).Curve) : Coefficient :=
  ((D).energy b : Coefficient) * R k i j b +
    ∑ p ∈ (D).splittings b, (R k i j p.2 * H j j p.1 -
      ∑ l, H i l p.1 * R k l j p.2)

/-- Normalized commutator equations at orders zero through two. -/
def Connection : Prop :=
  ∀ b ∈ (D).bounded 2, ∀ (k : Fin 3) (i j : Fin 4),
    (∑ p ∈ (D).splittings b, (eigen i p.1 - eigen j p.1) * R (k.val + 1) i j p.2) =
      covariant H R k.val i j b

/-- The diagonal of the next commutator vanishes for every fourth coefficient. -/
def Diagonal : Prop :=
  ∀ b ∈ (D).bounded 2, ∀ i, covariant H R 3 i i b = 0

private theorem diagonal_zero (hR : Connection H eigen R) (hd : Diagonal H R)
    (b : (X).Curve) (hb : b ∈ (D).bounded 2) (k : ℕ) (hk : k ≤ 3) (i : Fin 4) :
    covariant H R k i i b = 0 := by
  rcases lt_or_eq_of_le hk with h | rfl
  · rw [← hR b hb ⟨k, h⟩ i i]
    simp only [sub_self, zero_mul, Finset.sum_const_zero]
  exact hd b hb i

/-- The normalized equations, initial matrix and classical coefficients
determine the loop through order three on every retained curve. No
assumption on omitted classes or a fourth coefficient is needed. -/
theorem unique (hH : ∀ i j, H i j 0 = 0)
    (he : ∀ i j, i ≠ j → eigen i 0 ≠ eigen j 0)
    (hR : Connection H eigen R) (hd : Diagonal H R)
    (hR' : Connection H eigen R') (hd' : Diagonal H R')
    (hz : ∀ k ≤ 3, ∀ i j, R k i j 0 = R' k i j 0)
    (h0 : ∀ b ∈ (D).bounded 2, ∀ i j, R 0 i j b = R' 0 i j b)
    (b : (X).Curve) (hb : b ∈ (D).bounded 2) :
    ∀ k ≤ 3, ∀ i j, R k i j b = R' k i j b := by
  induction b using (measure (D).energy).wf.induction with
  | h b ih =>
    by_cases hb0 : b = 0
    · rw [hb0]
      exact hz
    have lower (p : (X).Curve × (X).Curve) (hp : p ∈ (D).splittings b) (h : p.1 ≠ 0) :
        ∀ k ≤ 3, ∀ i j, R k i j p.2 = R' k i j p.2 := by
      have hs := congrArg (D).energy (((D).mem_splittings ..).mp hp)
      rw [map_add] at hs
      have hn := mt ((D).energy_eq_zero_iff p.1).mp h
      have lt : (D).energy p.2 < (D).energy b := by omega
      exact ih p.2 lt (((D).mem_bounded ..).mpr
        (lt.le.trans (((D).mem_bounded ..).mp hb)))
    have diff (k : ℕ) (hk : k ≤ 3) (i j : Fin 4) :
        covariant H R k i j b - covariant H R' k i j b =
          ((D).energy b : Coefficient) * (R k i j b - R' k i j b) := by
      rw [covariant, covariant, add_sub_add_comm, mul_sub]
      refine add_eq_left.mpr (sub_eq_zero.mpr (Finset.sum_congr rfl fun p hp ↦ ?_))
      by_cases h : p.1 = 0
      · simp only [h, hH, zero_mul, mul_zero]
      simp only [lower p hp h k hk]
    intro k hk i j
    induction k with
    | zero => exact h0 b hb i j
    | succ k prev =>
      by_cases hij : i = j
      · subst j
        have eq := diff (k+1) hk i i
        rw [diagonal_zero H eigen R hR hd b hb _ hk,
          diagonal_zero H eigen R' hR' hd' b hb _ hk, sub_self] at eq
        have hn : ((D).energy b : Coefficient) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mt ((D).energy_eq_zero_iff b).mp hb0)
        exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left hn)
      have eq := diff k (by omega) i j
      rw [prev (by omega), sub_self, mul_zero, ← hR b hb ⟨k, hk⟩ i j,
        ← hR' b hb ⟨k, hk⟩ i j, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem (0, b) (((D).mem_splittings ..).mpr (zero_add _))] at eq
      · exact mul_left_cancel₀ (sub_ne_zero.mpr (he i j hij)) (sub_eq_zero.mp eq)
      intro p hp hne
      have hn : p.1 ≠ 0 := by
        intro h
        have hs := ((D).mem_splittings ..).mp hp
        rw [h, zero_add] at hs
        exact hne (Prod.ext h hs)
      rw [lower p hp hn (k+1) hk, sub_self]

end AxiomaticGW.GKM.HirzebruchTwoTransport

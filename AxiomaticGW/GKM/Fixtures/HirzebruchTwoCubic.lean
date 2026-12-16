/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.CurveClassGenusTwoSewing
public import AxiomaticGW.GKM.EquivariantCoefficients
public import AxiomaticGW.GKM.GiventalNovikovJet
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.NormNum

/-! # Cubic calibration on the exceptional ray of the first Hirzebruch surface

At twice the exceptional class the mixed splitting occurs exactly once.
Expose it in the moving-metric equation, the flat-unit equation and the
genus-two separating pullback. The latter uses the geometric sewing laws.
The diagonal formula from the normalized connection is an additional
test on the submitted tables, independent of symplecticity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoCubic

open EquivariantCoefficients
open HirzebruchTwoWindow (zero_mem exceptional_mem double_mem double_splittings)
open GiventalNovikovJet (Certified gramCoeff productCoeff translationCoeff translationRhs)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "S" => NovikovSeries D₁ Coefficient
local notation "M" => Matrix (Fin 4) (Fin 4) S

/-- A single outer splitting of the cubic coefficient of the Gram matrix.
The left loop and norm still convolve at the full class on their side. -/
def gramPart (g : Fin 4 → S) (R : ℕ → M) (μ ν : (X).Curve) (i j : Fin 4) : Coefficient :=
  ∑ a ∈ Finset.range 4, ∑ k, (-1 : Coefficient) ^ a *
    (productCoeff D₁ (R a k i) (g k) μ * R (3 - a) k j ν)

/-- The ordered splitting between the loop and translation in degree four. -/
def unitPart (R : ℕ → M) (T : ℕ → Fin 4 → S) (μ ν : (X).Curve) (i : Fin 4) : Coefficient :=
  ∑ a ∈ Finset.range 5, ∑ j, R a i j μ * T (4 - a) j ν

section
variable {g h : Fin 4 → S} {R : ℕ → M} {T : ℕ → Fin 4 → S}
    (c : Certified D₁ 2 3 g h R T)

include c

/-- The cubic coefficient of the moving-metric equation vanishes. -/
theorem symplectic_double (i j : Fin 4) :
    gramPart g R 0 β i j + gramPart g R ε ε i j + gramPart g R β 0 i j = 0 := by
  have hs : gramCoeff D₁ g R 3 β i j = 0 :=
    (c.symplectic 3 β double_mem i j).trans (if_neg (fun h ↦ (by decide : (3 : Fin 4).val ≠ 0) h.1))
  rw [← hs, gramCoeff, double_splittings]
  simp (disch := decide) only [gramPart, Finset.sum_insert, Finset.sum_singleton, mul_add,
    Finset.sum_add_distrib, add_assoc]

/-- The coefficient of the quartic translation is determined using all
three splittings, even when the mixed sum itself cancels. -/
theorem unit_double (i : Fin 4) :
    unitPart R T 0 β i + unitPart R T ε ε i + unitPart R T β 0 i =
      ∑ j, R 3 i j β := by
  have hs : translationCoeff D₁ R T 4 β i = ∑ j, R 3 i j β := by
    refine (c.flatUnit 4 β double_mem i).trans ?_
    change translationRhs D₁ R (3 + 1) β i = _
    rw [translationRhs, if_neg (by decide), sub_zero]
  rw [← hs, translationCoeff]
  simp (disch := decide) only [unitPart, productCoeff, double_splittings, Finset.sum_insert,
    Finset.sum_singleton, Finset.sum_add_distrib, add_assoc]

end

/-- The interior term in the cubic Gram equation at the ordered wall
indices (1,3) of the supplied energy-two calibration. -/
def mixedGram : Coefficient :=
  -(x^4 + 24*x^3*y + 290*x^2*y^2 + 24*x*y^3 + y^4) / (144*x^2*y*(x-y)^8)

/-- Omitting this term changes the equation over the character field. -/
theorem mixedGram_ne_zero : mixedGram ≠ 0 := by
  have hn := embed_ne_zero_of_eval
    (MvPolynomial.X 0 ^ 4 + 24 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      290 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      24 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 ^ 4)
    (fun _ ↦ 1) (by norm_num [MvPolynomial.eval₂Hom_X'])
  simp only [map_add, map_mul, map_pow, map_ofNat, embed_X_zero, embed_X_one] at hn
  exact div_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ x_ne_zero)) y_ne_zero)
    (pow_ne_zero _ x_sub_y_ne_zero))

/-- The normalized cubic diagonal on the first exceptional endpoint. -/
def diagonal : Coefficient := x * (x^2 + 24*x*y + 288*y^2) / (576*y*(x-y)^7)

theorem diagonal_ne_zero : diagonal ≠ 0 := by
  have hn := embed_ne_zero_of_eval
    (MvPolynomial.X 0 ^ 2 + 24 * MvPolynomial.X 0 * MvPolynomial.X 1 + 288 * MvPolynomial.X 1 ^ 2)
    (fun _ ↦ 1) (by norm_num [MvPolynomial.eval₂Hom_X'])
  simp only [map_add, map_mul, map_pow, map_ofNat, embed_X_zero, embed_X_one] at hn
  exact div_ne_zero (mul_ne_zero x_ne_zero hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) y_ne_zero) (pow_ne_zero _ x_sub_y_ne_zero))

open GiventalEllipticTwoFrame (handleStable)
local notation "U" => Fin 0
local notation "e" => handleStable

/-- At genus two the separating boundary has two elliptic vertices. The
repeated exceptional class yields one ordered pair in the effective monoid. -/
theorem separating_double {K V : Type} [CommRing K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
    {C : StableCurveCohomology K} {π : SymmetricPerfectPairing K V}
    {ω : (g : ℕ) → (A : Type) → [Fintype A] → StableArity g A →
      (μ : (X).Curve) → μ ∈ (D₁).bounded 2 → MultilinearMap K (fun _ : A ↦ V) (C.H g A)}
    (laws : CurveClassWindow.GenusTwoSewing (D := D₁) (E := 2) (C := C) π ω) :
    π.pairContractTarget (ω 1 (Option U) e 0 zero_mem) (ω 1 (Option U) e β double_mem) +
      π.pairContractTarget (ω 1 (Option U) e ε exceptional_mem)
        (ω 1 (Option U) e ε exceptional_mem) +
      π.pairContractTarget (ω 1 (Option U) e β double_mem) (ω 1 (Option U) e 0 zero_mem) =
      (C.separating 1 1 U U e e).toLinearMap.compMultilinearMap
        (ω 2 (U ⊕ U) (handleStable.separating e) β double_mem) := by
  let w (μ : (X).Curve) := if h : μ ∈ (D₁).bounded 2 then ω 1 (Option U) e μ h else 0
  trans ∑ q ∈ (D₁).splittings β, π.pairContractTarget (w q.1) (w q.2)
  · rw [double_splittings, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
    simp only [w, dif_pos zero_mem, dif_pos exceptional_mem, dif_pos double_mem]
  rw [← Finset.sum_coe_sort, ← laws.separating β double_mem]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨h₀, h₁⟩ := GiventalNovikovJet.split_bounded double_mem q.val q.property
  simp only [w, dif_pos h₀, dif_pos h₁]

end AxiomaticGW.GKM.HirzebruchTwoCubic

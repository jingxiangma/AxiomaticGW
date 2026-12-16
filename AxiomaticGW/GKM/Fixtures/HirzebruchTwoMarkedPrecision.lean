/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTensor
public import AxiomaticGW.GKM.GenusTwoLocalizationClass
public import AxiomaticGW.GKM.GiventalTestPrecision

/-! # The cubic packet on the one-marked genus-two space of dimension four

On the energy-two window of F₁, normalized transport fixes the first three
loop coefficients. Comparison with a higher-order solution on the same
frame leaves only a top-degree ambiguity. This statement concerns the
ancestor class, before the addition of stable-map rational tails.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoTransport

open EquivariantCoefficients
open GiventalNovikovJet (Certified)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series

variable {g h u : Fin 4 → Series} {R Y : ℕ → Mat} {T U : ℕ → Fin 4 → Series}
    {P Q η : Mat} {N : ℕ} {C : StableCurveCohomology Coefficient}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (c : Certified D 2 3 g h R T) (other : Certified D 2 N g h Y U) (hn : 3 ≤ N)
    {H : Fin 4 → Fin 4 → (X).Curve → Coefficient} {eigen : Fin 4 → (X).Curve → Coefficient}
    (hH : ∀ i j, H i j 0 = 0) (he : ∀ i j, i ≠ j → eigen i 0 ≠ eigen j 0)
    (hR : Connection H eigen R) (hdR : Diagonal H R)
    (hY : Connection H eigen Y) (hdY : Diagonal H Y)
    (hz : ∀ k ≤ 3, ∀ i j, R k i j 0 = Y k i j 0)
    (b : (X).Curve) (hb : b ∈ (D).bounded 2)
    (Z : StrataRealization C 2 (Fin 1)) (a : Fin 1 → Fin 4 → Coefficient)

local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "st" => GenusTwoLocalizationClass.stable 1

include hn hH he hR hdR hY hdY hz

/-- Given the same classical initial coefficients, the normalized equations
determine the class through degree three at every retained curve. At twice
the exceptional class the Novikov products include the interior splitting. -/
theorem marked_mod_top :
    (top).mkQ (frame.flatTensor c b hb 2 Z a) =
      (top).mkQ (frame.flatTensor other b hb 2 Z a) := by
  have loop := unique H eigen R Y hH he hR hdR hY hdY hz
    (fun d hd i j ↦ (c.normalized d hd i j).trans (other.normalized d hd i j).symm)
  rw [frame.flatTensor_apply, frame.flatTensor_apply]
  apply GiventalNovikovRestriction.surfaceClass_test_agree le_rfl frame frame c other b hb
    le_rfl hn (by intros; rfl) (by intros; rfl) (fun k hk i j d hd ↦ loop d hd k hk i j)
    (fun k hk i d hd ↦ translation_of_loop c (other.restrictEnergy le_rfl hn) loop d hd k hk i)
    (by intros; rfl) _ _ (by intros; rfl) Z (top).mkQ
  intro d hd x hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rcases eq_or_lt_of_le (show 4 ≤ d from hd) with rfl | h
  · exact hx
  · rw [C.eq_zero_of_dimension_lt 2 _ st d x hx h]
    exact (top).zero_mem

/-- Every positive cotangent power makes the two class products equal
without integration. The primary test is excluded. -/
theorem marked_mul_psi (ψ : PsiClasses C) (r : ℕ) (hr : 0 < r) :
    frame.flatTensor c b hb 2 Z a * ψ.monomial 2 _ st (fun _ ↦ r) =
      frame.flatTensor other b hb 2 Z a * ψ.monomial 2 _ st (fun _ ↦ r) := by
  have diff := (Submodule.Quotient.eq _).mp
    (marked_mod_top frame c other hn hH he hR hdR hY hdY hz b hb Z a)
  have hd : ψ.monomial 2 _ st (fun _ ↦ r) ∈ (C.H 2 (Fin 1)).degree r := by
    simpa only [Fin.sum_univ_one] using ψ.monomial_degree 2 (Fin 1) st (fun _ ↦ r)
  rw [← sub_eq_zero, ← sub_mul]
  exact C.eq_zero_of_dimension_lt 2 _ st _ _ (SetLike.mul_mem_graded diff hd)
    (by change 4 < 4 + r; omega)

end AxiomaticGW.GKM.HirzebruchTwoTransport

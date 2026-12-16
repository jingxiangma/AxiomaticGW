/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighRecurrence
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighReplay
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighSeeds

/-! # Polynomial character values for primitive genus-two descendants at every power ≥ 5

The original localized expression has poles on individual walls. Its initial values are
polynomials, and the recurrence on the squared tangent characters preserves the polynomial ring.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveHigh
open EquivariantCoefficients
open BlowupQuantumIdempotents (Index Direction)

/-- Native character numerators at powers five and six, in the original toric basis. -/
def firstPolynomials : (X : SurfaceTarget) → Direction X → Fin 2 → Index X → Polynomial
  | .plane, 0 => GenusTwoPrimitiveHighReplay.Plane.Generator0.numerators
  | .hirzebruchOne, 0 => GenusTwoPrimitiveHighReplay.OneBlowup.Generator0.numerators
  | .hirzebruchOne, 1 => GenusTwoPrimitiveHighReplay.OneBlowup.Generator1.numerators
  | .blowupTwo, 0 => GenusTwoPrimitiveHighReplay.TwoBlowups.Generator0.numerators
  | .blowupTwo, 1 => GenusTwoPrimitiveHighReplay.TwoBlowups.Generator1.numerators
  | .blowupTwo, 2 => GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2.numerators

/-- Native character numerators at the five powers from seven through eleven. -/
def nextPolynomials : (X : SurfaceTarget) → Direction X → Fin 5 → Index X → Polynomial
  | .plane, 0 => GenusTwoPrimitiveHighSeeds.Plane.Generator0.numerators
  | .hirzebruchOne, 0 => GenusTwoPrimitiveHighSeeds.OneBlowup.Generator0.numerators
  | .hirzebruchOne, 1 => GenusTwoPrimitiveHighSeeds.OneBlowup.Generator1.numerators
  | .blowupTwo, 0 => GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator0.numerators
  | .blowupTwo, 1 => GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator1.numerators
  | .blowupTwo, 2 => GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator2.numerators

/-- Offset zero includes the collision at power five. The other six values initialize the
recurrence on the oriented flags. -/
def initialPolynomial (X : SurfaceTarget) (d : Direction X) (m : Fin 7) (j : Index X) :
    Polynomial :=
  if h : m.val < 2 then firstPolynomials X d ⟨m.val, h⟩ j
  else nextPolynomials X d ⟨m.val-2, by omega⟩ j

private theorem value_first (X : SurfaceTarget) (d : Direction X) (m : Fin 2) (j : Index X) :
    value X d m.val j = embed (firstPolynomials X d m j) := by
  match X, d with
  | .plane, 0 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.Plane.Generator0.equivariant,
      GenusTwoPrimitiveHighReplay.Plane.Generator0.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.Plane.Generator0.exact_value m j
  | .hirzebruchOne, 0 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.OneBlowup.Generator0.equivariant,
      GenusTwoPrimitiveHighReplay.OneBlowup.Generator0.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.OneBlowup.Generator0.exact_value m j
  | .hirzebruchOne, 1 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.OneBlowup.Generator1.equivariant,
      GenusTwoPrimitiveHighReplay.OneBlowup.Generator1.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.OneBlowup.Generator1.exact_value m j
  | .blowupTwo, 0 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator0.equivariant,
      GenusTwoPrimitiveHighReplay.TwoBlowups.Generator0.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.TwoBlowups.Generator0.exact_value m j
  | .blowupTwo, 1 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator1.equivariant,
      GenusTwoPrimitiveHighReplay.TwoBlowups.Generator1.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.TwoBlowups.Generator1.exact_value m j
  | .blowupTwo, 2 =>
    simpa only [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2.equivariant,
      GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2.denominators, map_one, div_one]
      using GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2.exact_value m j

private theorem value_next (X : SurfaceTarget) (d : Direction X) (m : Fin 5) (j : Index X) :
    value X d (m.val+2) j = embed (nextPolynomials X d m j) := by
  match X, d with
  | .plane, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.Plane.Generator0.exact_value m j
  | .hirzebruchOne, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.OneBlowup.Generator0.exact_value m j
  | .hirzebruchOne, 1 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.OneBlowup.Generator1.exact_value m j
  | .blowupTwo, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator0.exact_value m j
  | .blowupTwo, 1 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator1.exact_value m j
  | .blowupTwo, 2 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator2.exact_value m j

/-- The full two-character wall expression equals its archived polynomial on all seven offsets. -/
theorem initial_eq (X : SurfaceTarget) (d : Direction X) (m : Fin 7) (j : Index X) :
    value X d m.val j = embed (initialPolynomial X d m j) := by
  unfold initialPolynomial
  split_ifs with h
  · exact value_first X d ⟨m.val, h⟩ j
  · have e := value_next X d ⟨m.val-2, by omega⟩ j
    simpa only [Nat.sub_add_cancel (by omega : 2 ≤ m.val)] using e

/-- The polynomial numerator of the one-marked descendant of power `m+5`. -/
def polynomialValue (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) : Polynomial :=
  if h : m < 7 then initialPolynomial X d ⟨m, h⟩ j
  else
    let u : Polynomial := MvPolynomial.X 0
    let v : Polynomial := MvPolynomial.X 1
    sigma1 u v * polynomialValue X d (m-2) j -
      sigma2 u v * polynomialValue X d (m-4) j +
      sigma3 u v * polynomialValue X d (m-6) j
termination_by m
decreasing_by all_goals omega

/-- Every primitive descendant of power at least five is a polynomial over the two characters. -/
theorem value_eq_embed (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) :
    value X d m j = embed (polynomialValue X d m j) := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    rw [polynomialValue]
    split_ifs with hn
    · exact initial_eq X d ⟨n, hn⟩ j
    · let m := n-7
      have he : n = m+7 := by dsimp only [m]; omega
      rw [he, value_recurrence, ih (m+5) (by omega), ih (m+3) (by omega), ih (m+1) (by omega)]
      simp only [sigma1, sigma2, sigma3, map_add, map_sub, map_mul, map_pow,
        embed_X_zero, embed_X_one, show m+7-2 = m+5 by omega, show m+7-4 = m+3 by omega,
        show m+7-6 = m+1 by omega]

/-- The only nonzero ordinary value in the family is the plane line with one unit at power five. -/
def ordinaryValue (X : SurfaceTarget) (m : ℕ) (j : Index X) : ℚ :=
  if X = .plane ∧ m = 0 ∧ j.val = 0 then 1/128 else 0

private theorem first_atZero (X : SurfaceTarget) (d : Direction X) (m : Fin 2) (j : Index X) :
    atZero (firstPolynomials X d m j) = ordinaryValue X m.val j := by
  cases X <;> fin_cases d
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.Plane.Generator0.numerators,
        ordinaryValue, atZero]
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.OneBlowup.Generator0.numerators,
        ordinaryValue, atZero]
    decide
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.OneBlowup.Generator1.numerators,
        ordinaryValue, atZero]
    decide
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator0.numerators,
        ordinaryValue, atZero]
    decide
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator1.numerators,
        ordinaryValue, atZero]
    decide
  · fin_cases m <;> fin_cases j <;>
      norm_num [firstPolynomials, GenusTwoPrimitiveHighReplay.TwoBlowups.Generator2.numerators,
        ordinaryValue, atZero]
    decide

private theorem next_atZero (X : SurfaceTarget) (d : Direction X) (m : Fin 5) (j : Index X) :
    atZero (nextPolynomials X d m j) = 0 := by
  match X, d with
  | .plane, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.Plane.Generator0.constant_zero m j
  | .hirzebruchOne, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.OneBlowup.Generator0.constant_zero m j
  | .hirzebruchOne, 1 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.OneBlowup.Generator1.constant_zero m j
  | .blowupTwo, 0 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator0.constant_zero m j
  | .blowupTwo, 1 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator1.constant_zero m j
  | .blowupTwo, 2 =>
    simpa only [nextPolynomials] using
      GenusTwoPrimitiveHighSeeds.TwoBlowups.Generator2.constant_zero m j

/-- Evaluation of the polynomial numerator at the ordinary origin. -/
theorem polynomialValue_atZero (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) :
    atZero (polynomialValue X d m j) = ordinaryValue X m j := by
  rw [polynomialValue]
  split_ifs with hm
  · rw [initialPolynomial]
    split_ifs with h
    · exact first_atZero X d ⟨m, h⟩ j
    · change ¬m < 2 at h
      rw [next_atZero, ordinaryValue, if_neg (by rintro ⟨_, e, _⟩; omega)]
  · rw [ordinaryValue, if_neg (by rintro ⟨_, e, _⟩; omega)]
    simp only [sigma1, sigma2, sigma3, map_add, map_mul, map_sub, map_pow]
    have hx (i : Fin 2) : atZero (MvPolynomial.X i) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
    simp only [hx, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]

/-- The complete localization specializes at zero in both torus characters at every power. -/
theorem specializes_value (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) :
    Specializes (value X d m j) (ordinaryValue X m j) :=
  polynomialValue_atZero X d m j ▸ specializes_of_eq_polynomial _ (value_eq_embed X d m j)

end AxiomaticGW.GKM.GenusTwoPrimitiveHigh

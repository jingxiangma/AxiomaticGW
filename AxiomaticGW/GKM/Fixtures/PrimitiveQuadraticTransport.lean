/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliLoop

/-! # Quadratic transport in the moving projector basis

In a primitive curve direction, the displacement of the input projector
multiplies its entire classical Bernoulli series. Clearing the off-diagonal
resolvent denominator through order two determines the normalized quadratic
entry. The even adjoint sign fixes the remaining diagonal. These conditions
characterize the algebraic jet without asserting geometric reconstruction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveQuadraticTransport

open EquivariantCoefficients SemisimpleCalibration
open BlowupQuantumIdempotents (Index Direction)
open EquivariantCalibrationReplay (request)
open PrimitiveQuadraticLoop (quadratic quadratic_coefficient)
open PrimitiveElliptic (linear)
open PrimitiveTaylorTranslation (SignedAdjoint)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open ClassicalBernoulliLoop (entry constant_entry linear_entry quadratic_entry)
open PowerSeries

variable (X : SurfaceTarget) (d : Direction X)

/-- Full-curve coefficient of the lifted input projector at a fixed output point. -/
def displacement (i j : Index X) : Coefficient :=
  FirstOrderFixedPoints.coeff (FirstOrderFixedPoints.projector (request X).euler
    (presentation X).pairs (presentation X).weights j) d i

private theorem linear_off (i j : Index X) (hij : i ≠ j) :
    linear X d 0 i j = -fixedOperator X 0 d i j / gap X d i j ^ 2 := by
  rw [linear, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero,
    PrimitiveLoopTranslation.offDiagonal, if_neg hij]

/-- A representative through degree two in the original fixed-point basis.
Only the projector displacement is multiplied by the classical series here,
since the unknown `Q` already contains the mixed term. -/
def transported (Q : Matrix (Index X) (Index X) Coefficient) (i j : Index X) :
    PowerSeries Coefficient :=
  C (displacement X d i j) * entry X j +
    PowerSeries.X * (C (linear X d 0 i j) + PowerSeries.X * C (Q i j))

/-- The three off-diagonal resolvent equations reduce to one recurrence.
The native projector transition gives both the constant and linear equations. -/
theorem resolvent_iff (Q : Matrix (Index X) (Index X) Coefficient)
    (i j : Index X) (hij : i ≠ j) :
    (∀ n : Fin 3, coeff n ((PowerSeries.X - C (gap X d i j)) * transported X d Q i j) =
      coeff n (C (fixedOperator X 0 d i j) * entry X j)) ↔
    gap X d i j * (Q i j - linear X d 0 i j * bernoulliOne X j) = linear X d 0 i j := by
  have hg := gap_ne_zero X d i j hij
  have ht := projector_transition X d i j hij
  have hc : gap X d i j * displacement X d i j = -fixedOperator X 0 d i j := by
    rw [displacement, ← ht.1, mul_div_cancel₀ _ hg]
  have hl : gap X d i j * linear X d 0 i j = displacement X d i j := by
    rw [linear_off X d i j hij, ht.2, mul_div_cancel₀ _ hg]
    rfl
  have eq : coeff 2 ((PowerSeries.X - C (gap X d i j)) * transported X d Q i j) =
      coeff 2 (C (fixedOperator X 0 d i j) * entry X j) ↔
      gap X d i j * (Q i j - linear X d 0 i j * bernoulliOne X j) = linear X d 0 i j := by
    simp only [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, transported, map_add,
      coeff_zero_C, coeff_zero_X_mul, coeff_succ_C, linear_entry,
      quadratic_entry, mul_add, mul_sub, ← mul_assoc (gap X d i j), hc, hl]
    constructor <;> intro h <;> linear_combination -h
  have h0 : coeff 0 (entry X j) = 1 := (coeff_zero_eq_constantCoeff_apply _).trans
    (constant_entry X j)
  constructor
  · exact fun h ↦ eq.mp (h 2)
  intro h n
  fin_cases n
  · simp only [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, transported, map_add,
      h0, mul_one, add_zero, hc, zero_sub, neg_neg]
  · simp only [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, transported, map_add,
      coeff_zero_C, coeff_zero_X_mul, h0, linear_entry, mul_one, mul_add,
      ← mul_assoc (gap X d i j), hc, hl]
    ring
  · exact eq.mpr h

/-- The actual positive coefficient solves the normalized resolvent recurrence. -/
theorem recurrence (i j : Index X) (hij : i ≠ j) :
    gap X d i j * ((quadratic X i j).snd d - linear X d 0 i j * bernoulliOne X j) =
      linear X d 0 i j := by
  rw [quadratic_coefficient, add_sub_cancel_left, PrimitiveTaylorTranslation.offDiagonal,
    if_neg hij, CalibrationSpectrum.taylorCoefficient, linear_off X d i j hij, pow_succ]
  field_simp [gap_ne_zero X d i j hij]

/-- Subtracting the transported Bernoulli term leaves a skew-adjoint coefficient. -/
theorem signed :
    SignedAdjoint X 2 ((Matrix.of fun i j ↦ (quadratic X i j).snd d) -
      linear X d 0 * Matrix.diagonal (bernoulliOne X)) := by
  have h : (Matrix.of fun i j ↦ (quadratic X i j).snd d) -
      linear X d 0 * Matrix.diagonal (bernoulliOne X) =
      PrimitiveTaylorTranslation.offDiagonal X d 2 := by
    funext i j
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_diagonal, quadratic_coefficient,
      add_sub_cancel_left]
  rw [h, ← (PrimitiveTaylorTranslation.even_completion X (by decide : Even 2) d _
    (Or.inr rfl)).2]
  exact (PrimitiveTaylorTranslation.signed_iff X d 2 _).mpr (Or.inr rfl)

/-- At order two the adjoint sign removes the diagonal freedom left by the
off-diagonal equations. -/
theorem unique (Q : Matrix (Index X) (Index X) Coefficient)
    (hrec : ∀ i j, i ≠ j →
      gap X d i j * (Q i j - linear X d 0 i j * bernoulliOne X j) = linear X d 0 i j)
    (hsigned : SignedAdjoint X 2 (Q - linear X d 0 * Matrix.diagonal (bernoulliOne X))) :
    Q = fun i j ↦ (quadratic X i j).snd d := by
  funext i j
  by_cases h : i = j
  · subst j
    have hz := PrimitiveTaylorTranslation.even_diagonal_zero X (by decide : Even 2) hsigned i
    have ht := PrimitiveTaylorTranslation.even_diagonal_zero X (by decide : Even 2) (signed X d) i
    exact sub_left_inj.mp (hz.trans ht.symm)
  exact sub_left_inj.mp (mul_left_cancel₀ (gap_ne_zero X d i j h)
    ((hrec i j h).trans (recurrence X d i j h).symm))

/-- There is exactly one normalized positive coefficient in each curve direction. -/
theorem existsUnique :
    ∃! Q : Matrix (Index X) (Index X) Coefficient,
      (∀ i j, i ≠ j →
        gap X d i j * (Q i j - linear X d 0 i j * bernoulliOne X j) = linear X d 0 i j) ∧
      SignedAdjoint X 2 (Q - linear X d 0 * Matrix.diagonal (bernoulliOne X)) :=
  ⟨fun i j ↦ (quadratic X i j).snd d, ⟨recurrence X d, signed X d⟩,
    fun Q h ↦ unique X d Q h.1 h.2⟩

end AxiomaticGW.GKM.PrimitiveQuadraticTransport

/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTransport

/-! # Cubic transport at a primitive curve

The resolvent fixes the off-diagonal entries after multiplication by the
classical Bernoulli series on the right. The metric sign alone leaves the
odd diagonal free. In the normalized moving-frame differential equation
that diagonal is fixed by the next commutator. This is a characterization
of the algebraic solution, conditional on this transport law for the target.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicTransport

open EquivariantCoefficients SemisimpleCalibration PowerSeries
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveElliptic (linear linear_diagonal moving)
open PrimitiveQuadraticTransport (displacement)
open PrimitiveQuadraticLoop (quadratic quadratic_coefficient)
open PrimitiveTaylorTranslation (offDiagonal)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open ClassicalBernoulliLoop (entry quadratic_entry)

variable (X : SurfaceTarget) (d : Direction X)

local notation "Mat" => Matrix (Index X) (Index X) Coefficient

/-- The primitive coefficient of the quadratic loop, in moving coordinates. -/
def second : Mat := fun i j ↦ (quadratic X i j).snd d

/-- Candidate positive cubic coefficient. Both mixed terms use the input
column's Bernoulli series, as in the quadratic transport. -/
def cubic : Mat := fun i j ↦
  linear X d 0 i j * (bernoulliOne X j ^ 2 / 2) +
    offDiagonal X d 2 i j * bernoulliOne X j + offDiagonal X d 3 i j

theorem cubic_diagonal (i : Index X) : cubic X d i i = 0 := by
  simp only [cubic, linear_diagonal, Pi.zero_apply, offDiagonal, if_true, zero_mul, zero_add]

private theorem gap_linear (i j : Index X) (hij : i ≠ j) :
    gap X d i j * linear X d 0 i j = displacement X d i j := by
  rw [linear, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero,
    PrimitiveLoopTranslation.offDiagonal, if_neg hij, (projector_transition X d i j hij).2,
    mul_div_cancel₀ _ (gap_ne_zero X d i j hij)]
  rfl

/-- Recurrence after removing the mixed term containing the second
Bernoulli coefficient. -/
theorem recurrence (i j : Index X) (hij : i ≠ j) :
    gap X d i j * (cubic X d i j - linear X d 0 i j * (bernoulliOne X j ^ 2 / 2)) =
      second X d i j := by
  have h₂ : gap X d i j * offDiagonal X d 2 i j = linear X d 0 i j := by
    have h := PrimitiveQuadraticTransport.recurrence X d i j hij
    rwa [quadratic_coefficient, add_sub_cancel_left] at h
  have h₃ : gap X d i j * offDiagonal X d 3 i j = offDiagonal X d 2 i j := by
    simp only [offDiagonal, if_neg hij, CalibrationSpectrum.taylorCoefficient]
    rw [pow_succ (gap X d i j) (2 + 1)]
    field_simp [gap_ne_zero X d i j hij]
  rw [cubic, add_assoc, add_sub_cancel_left, mul_add, ← mul_assoc, h₂, h₃,
    second, quadratic_coefficient]

/-- Primitive transport in the original fixed-point frame. The displaced
projector multiplies the entire classical series. -/
def transported (B : Mat) (i j : Index X) : PowerSeries Coefficient :=
  PrimitiveQuadraticTransport.transported X d (second X d) i j +
    PowerSeries.X * (PowerSeries.X * (PowerSeries.X * C (B i j)))

/-- Through order three the off-diagonal resolvent gives exactly the next
recurrence. The classical cubic coefficient cancels with the displacement. -/
theorem resolvent_iff (B : Mat) (i j : Index X) (hij : i ≠ j) :
    (∀ n : Fin 4, coeff n ((PowerSeries.X - C (gap X d i j)) * transported X d B i j) =
      coeff n (C (fixedOperator X 0 d i j) * entry X j)) ↔
    gap X d i j * (B i j - linear X d 0 i j * (bernoulliOne X j ^ 2 / 2)) =
      second X d i j := by
  have hc : gap X d i j * displacement X d i j = -fixedOperator X 0 d i j := by
    rw [displacement, ← (projector_transition X d i j hij).1,
      mul_div_cancel₀ _ (gap_ne_zero X d i j hij)]
  have eq : coeff 3 ((PowerSeries.X - C (gap X d i j)) * transported X d B i j) =
      coeff 3 (C (fixedOperator X 0 d i j) * entry X j) ↔
      gap X d i j * (B i j - linear X d 0 i j * (bernoulliOne X j ^ 2 / 2)) =
        second X d i j := by
    simp only [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, transported, map_add,
      PrimitiveQuadraticTransport.transported, coeff_zero_C, coeff_zero_X_mul, coeff_succ_C,
      quadratic_entry, mul_add, mul_sub, ← mul_assoc (gap X d i j), hc, gap_linear X d i j hij]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · exact fun h ↦ eq.mp (h 3)
  intro h n
  have low := (PrimitiveQuadraticTransport.resolvent_iff X d (second X d) i j hij).mpr
    (PrimitiveQuadraticTransport.recurrence X d i j hij)
  refine Fin.lastCases (eq.mpr h) (fun k ↦ ?_) n
  specialize low k
  fin_cases k <;> simpa only [Fin.val_castSucc, transported, mul_add, map_add, sub_mul,
    map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, mul_zero, sub_zero,
    add_zero] using low

/-- Coefficient of `(q ∂q P) P⁻¹` in the primitive curve parameter for the
moving basis `P = I + qM` in classical fixed-point coordinates. -/
def connection : Mat := fun i j ↦ moving X d (Pi.single j 1) i

/-- The right side of the normalized moving-frame differential equation
at the primitive curve and Taylor order `m`. Here the degree operator has
been divided by the anticanonical energy of the generator. -/
def derivative (m : ℕ) (B : Mat) : Mat :=
  let D := Matrix.diagonal fun j ↦ coeff m (entry X j)
  B - connection X d * D + D * Matrix.diagonal (Matrix.diag (connection X d))

/-- One entry of the next commutator equation for the primitive
coefficients `B` and `Y` of successive orders. The change of eigenvalue
commutes with the classical loop since both are diagonal. -/
def commutator (m : ℕ) (B Y : Mat) (i j : Index X) : Prop :=
  gap X d i j * Y i j = derivative X d m B i j

/-- The order-three commutator and the resolvent give the same condition
away from the diagonal. -/
theorem commutator_iff (B : Mat) (i j : Index X) (hij : i ≠ j) :
    commutator X d 2 (second X d) B i j ↔
    (∀ n : Fin 4, coeff n ((PowerSeries.X - C (gap X d i j)) * transported X d B i j) =
      coeff n (C (fixedOperator X 0 d i j) * entry X j)) := by
  have hd : displacement X d i j = -connection X d i j := by
    rw [displacement, FirstOrderFixedPoints.projector_coefficient, Pi.neg_apply]
    rfl
  rw [resolvent_iff X d B i j hij, mul_sub, ← mul_assoc, gap_linear X d i j hij, hd]
  simp only [commutator, derivative, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_apply_ne _ hij, zero_mul, add_zero, quadratic_entry, neg_mul, sub_neg_eq_add,
    eq_sub_iff_add_eq]

private theorem diagonal_iff (m : ℕ) (B Y : Mat) (i : Index X) :
    commutator X d m B Y i i ↔ B i i = 0 := by
  simp only [commutator, gap, sub_self, zero_div, zero_mul, derivative, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diag_apply,
    mul_comm (connection X d i i), sub_add_cancel, eq_comm]

/-- The next commutator determines the odd diagonal, which would be
unconstrained by the signed adjoint condition alone. -/
theorem commutator_diagonal_iff (B Y : Mat) (i : Index X) :
    commutator X d 3 B Y i i ↔ B i i = 0 :=
  diagonal_iff X d 3 B Y i

/-- Existence of a next coefficient obeying the normalized commutator
is equivalent to the vanishing of the primitive cubic diagonal. -/
theorem extends_iff (B : Mat) :
    (∃ Y : Mat, ∀ i j, commutator X d 3 B Y i j) ↔ ∀ i, B i i = 0 := by
  constructor
  · rintro ⟨Y, hY⟩ i
    exact (commutator_diagonal_iff X d B Y i).mp (hY i i)
  intro h
  refine ⟨fun i j ↦ derivative X d 3 B i j / gap X d i j, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    exact (commutator_diagonal_iff X d B _ i).mpr (h i)
  exact mul_div_cancel₀ _ (gap_ne_zero X d i j hij)

/-- The candidate solves all four off-diagonal transport equations. -/
theorem resolvent (i j : Index X) (hij : i ≠ j) (n : Fin 4) :
    coeff n ((PowerSeries.X - C (gap X d i j)) * transported X d (cubic X d) i j) =
      coeff n (C (fixedOperator X 0 d i j) * entry X j) :=
  (resolvent_iff X d _ i j hij).mpr (recurrence X d i j hij) n

/-- The candidate solves the normalized commutator from the preceding
quadratic coefficient, including the diagonal equations. -/
theorem cubic_commutator (i j : Index X) :
    commutator X d 2 (second X d) (cubic X d) i j := by
  by_cases hij : i = j
  · subst j
    rw [diagonal_iff, second, quadratic_coefficient, linear_diagonal, Pi.zero_apply, zero_mul,
      zero_add, offDiagonal, if_pos rfl]
  exact (commutator_iff X d _ i j hij).mpr (resolvent X d i j hij)

/-- Uniqueness uses the next equation only on the diagonal. -/
theorem unique (B : Mat)
    (h : ∀ i j, commutator X d 2 (second X d) B i j)
    (Y : Mat) (hY : ∀ i, commutator X d 3 B Y i i) :
    B = cubic X d := by
  funext i j
  by_cases hij : i = j
  · subst j
    rw [cubic_diagonal]
    exact (commutator_diagonal_iff X d B Y i).mp (hY i)
  exact mul_left_cancel₀ (gap_ne_zero X d i j hij)
    ((show gap X d i j * B i j = _ from h i j).trans (cubic_commutator X d i j).symm)

/-- Among algebraic candidates, the cubic coefficient is the unique one
solving the normalized order-three equation and admitting an order-four
extension. Applying this to a geometric theory requires its transport law. -/
theorem existsUnique :
    ∃! B : Mat, (∀ i j, commutator X d 2 (second X d) B i j) ∧
      ∃ Y : Mat, ∀ i j, commutator X d 3 B Y i j := by
  refine ⟨cubic X d, ⟨cubic_commutator X d, (extends_iff X d _).mpr (cubic_diagonal X d)⟩, ?_⟩
  rintro B ⟨h, Y, hY⟩
  exact unique X d B h Y (fun i ↦ hY i i)

end AxiomaticGW.GKM.PrimitiveCubicTransport

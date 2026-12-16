/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllTails

/-! # The interior factor of the exceptional double calibration

Put the primitive exceptional operator in the same fixed basis as the
degree-two formula. The diagonal is needed at power zero. At every
positive power only the two ordered opposite ends remain.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "M" => Matrix (Fin 4) (Fin 4) Coefficient
local notation "Π₀" => StateSpaceCertificate.Request.restrictions (request X)
local notation "Λ" => Matrix.diagonal (StateSpaceCertificate.Request.euler (request X))

open PrimitiveEllipticAllPowers (fixedMatrix)
open CalibrationSpectrum (pull)

/-- Restricting both insertions leaves four contributions on the exceptional wall. -/
theorem pull_wall (l r s t : Coefficient) (i j : Fin 4) :
    pull Π₀ (wallBlock l r s t) i j =
      Π₀ 1 i * (l * Π₀ 1 j + r * Π₀ 3 j) +
      Π₀ 3 i * (s * Π₀ 1 j + t * Π₀ 3 j) := by
  rw [pull, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply]
  simp +decide [wallBlock, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The primary two-point coefficient is the signed difference form. -/
theorem primitive_fixed_zero :
    fixedMatrix X 0 0 = wallBlock (1/(x-y)^2) (-1/(x-y)^2) (-1/(x-y)^2) (1/(x-y)^2) := by
  let V := (tables X).inverse
  have hp : Π₀ * V = 1 := by
    rw [← (accepted X).restrictions_eq]
    exact (accepted X).restrictions_inverse
  have recover (F : M) : pull V (pull Π₀ F) = F := by
    simp only [pull, Matrix.mul_assoc, hp, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← transpose_mul, hp, transpose_one, Matrix.one_mul]
  apply (Function.LeftInverse.injective (show Function.LeftInverse (pull V) (pull Π₀) from recover))
  rw [← PrimitiveEllipticAllPowers.toric, show PrimitiveEllipticAllPowers.toric X 0 0 = paired X 0 0
    from PrimitiveEllipticAllPowers.toric_native X 0 0]
  funext i j
  rw [pull_wall]
  have h₁ : Π₀ 1 = ![1, 0, y, 0] := rfl
  have h₃ : Π₀ 3 = ![1, 0, x, 0] := rfl
  rw [h₁, h₃]
  fin_cases i <;> fin_cases j <;>
    simp +decide [paired, EquivariantCalibrationData.OneBlowup.paired, Matrix.cons_val_two] <;>
    field_simp [x_sub_y_ne_zero] <;> ring

/-- At positive power, only opposite fixed states survive the placement sum. -/
theorem primitive_fixed_positive (n : ℕ) (hn : 0 < n) :
    fixedMatrix X 0 n =
      wallBlock 0 ((x-y)^n * (-1/(x-y)^2)) ((y-x)^n * (-1/(x-y)^2)) 0 := by
  have hz : SemisimpleCalibration.fixedPaired X 0 0 = fixedMatrix X 0 0 := by
    funext i j
    rw [PrimitiveEllipticAllPowers.fixedMatrix_entry, pow_zero, one_mul]
  funext i j
  rw [PrimitiveEllipticAllPowers.fixedMatrix_entry, hz, primitive_fixed_zero,
    SemisimpleCalibration.gap]
  have he : energy X 0 = 1 := rfl
  have ht : (request X).tangentSum = ![x-2*y, x, y-2*x, y] := rfl
  rw [he, ht, Nat.cast_one, div_one]
  fin_cases i <;> fin_cases j <;>
    simp +decide [wallBlock, Matrix.cons_val_two, zero_pow hn.ne']

/-- Fixed-point action of the primitive calibration on arbitrary flat inputs. -/
theorem primitive_restrict (n : ℕ) (a : Fin 4 → Coefficient) :
    Π₀ *ᵥ GeneratorProjection.calibration X (n+1) (generator X 0) a =
      (Λ * fixedMatrix X 0 n) *ᵥ (Π₀ *ᵥ a) := by
  have hm : Π₀ * (GeneratorProjection.calibration X (n+1) (generator X 0)).toMatrix' =
      Λ * fixedMatrix X 0 n * Π₀ := by
    funext i j
    have h := PrimitiveEllipticAllPowers.restrict_column X 0 n j
    rw [← GeneratorProjection.calibration_column] at h
    exact congrFun h i
  rw [mulVec_mulVec, ← hm, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- The exceptional coordinate of the primitive transfer. Both orientations
use the signed cotangent of the opposite endpoint. -/
theorem primitive_coordinate (n : ℕ) (hn : 0 < n) (a : Fin 4 → Coefficient) :
    GeneratorProjection.calibration X (n+1) ![1, 0] a 2 =
      ((x-y)^n*y*(a 0+x*a 2)+(y-x)^n*x*(a 0+y*a 2))/(x-y)^2 := by
  let b := GeneratorProjection.calibration X (n+1) (generator X 0) a
  have h := primitive_restrict n a
  rw [primitive_fixed_positive n hn, restrict_wall] at h
  have r₁ (v : Fin 4 → Coefficient) : (Π₀ *ᵥ v) 1 = v 0 + y*v 2 := by
    rw [mulVec_apply_eq_sum, Fin.sum_univ_four]
    change 1 * v 0 + 0 * v 1 + y * v 2 + 0 * v 3 = _
    ring
  have r₃ (v : Fin 4 → Coefficient) : (Π₀ *ᵥ v) 3 = v 0 + x*v 2 := by
    rw [mulVec_apply_eq_sum, Fin.sum_univ_four]
    change 1 * v 0 + 0 * v 1 + x * v 2 + 0 * v 3 = _
    ring
  rw [r₁, r₃] at h
  have he : (Π₀ *ᵥ b) 3 - (Π₀ *ᵥ b) 1 = (x-y)*b 2 := by rw [r₃, r₁]; ring
  rw [← show generator X 0 = ![1, 0] by decide +kernel]
  apply mul_left_cancel₀ x_sub_y_ne_zero
  rw [← he]
  unfold b
  rw [h]
  simp only [Matrix.cons_val_three, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
  field_simp [x_sub_y_ne_zero]
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow

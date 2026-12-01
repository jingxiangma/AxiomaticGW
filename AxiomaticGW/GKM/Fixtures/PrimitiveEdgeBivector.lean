/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveTaylorTranslation
import Mathlib.Algebra.Ring.GeomSum

/-!
# Edge insertions for the primitive-degree Givental loop

Use the inverse-loop convention of Pandharipande–Pixton–Zvonkine, Definition 2.2
of *Relations on the moduli space of curves via 3-spin structures*. Each Taylor
coefficient acts on the inverse Gram matrix of the lifted projectors. For loop power
`a + b + 1`, the two flags receive cotangent powers `a,b` and sign `(-1)^b`.
The loop has square-zero Novikov degree and its odd diagonal gauges are supplied by
the translation. All formulas concern this truncation over the two-character field.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveEdgeBivector
open Matrix EquivariantCoefficients FirstOrderFixedPoints
open SemisimpleCalibration (presentation)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveTaylorTranslation
noncomputable section

variable (X : SurfaceTarget)
local notation "A[" X "]" => Scalars Coefficient (Direction X)

/-- The two upper state indices at a node with ordered cotangent powers `a,b`. -/
def flagCoefficient (a b : ℕ) (u : Direction X → Index X → Coefficient) :
    Matrix (Index X) (Index X) (Scalars Coefficient (Direction X)) :=
  ((-1 : A[X])^b) • (coefficient X (a + b + 1) u * (presentation X).inverseGram)

/-- At primitive Novikov degree the inverse metric contributes its classical Euler weight
at the second flag. -/
theorem flagCoefficient_direction (a b : ℕ) (u : Direction X → Index X → Coefficient)
    (i j : Index X) (d : Direction X) :
    (flagCoefficient X a b u i j).snd d =
      (-1)^b * ((presentation X).request.euler j * withTranslation X d (a + b + 1) (u d) i j) := by
  simp only [flagCoefficient, Matrix.smul_apply, smul_eq_mul,
    BlowupQuantumIdempotents.Presentation.inverseGram, Matrix.mul_diagonal, coefficient,
    inverseNorm, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_pow,
    TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_one, op_smul_eq_smul, zero_mul, zero_smul,
    zero_add, add_zero, Pi.smul_apply, smul_eq_mul]

private theorem inverseGram_adjoint (m : ℕ) (u : Direction X → Index X → Coefficient)
    (hu : ∀ d, Admissible X d m (u d)) :
    (presentation X).inverseGram * (coefficient X m u).transpose =
      ((-1 : A[X])^(m + 1)) • (coefficient X m u * (presentation X).inverseGram) := by
  let S := presentation X
  have hi := S.gram_mul_inverse
  have ih := mul_eq_one_comm.mp hi
  have h := congrArg (fun M ↦ S.inverseGram * M * S.inverseGram) (gram_signedAdjoint X m u hu)
  simpa only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc S.inverseGram S.gram,
    ih, one_mul, Matrix.mul_assoc, hi, mul_one, S] using h

/-- Exchanging the two half-edges transposes their bivector, even on a self-loop. -/
theorem flag_swap (a b : ℕ) (u : Direction X → Index X → Coefficient)
    (hu : ∀ d, Admissible X d (a + b + 1) (u d)) :
    (flagCoefficient X a b u).transpose = flagCoefficient X b a u := by
  rw [flagCoefficient, flagCoefficient, transpose_smul, transpose_mul,
    show (presentation X).inverseGram.transpose = (presentation X).inverseGram from
      Matrix.diagonal_transpose _, inverseGram_adjoint X _ _ hu, smul_smul, Nat.add_comm b a]
  congr 1
  rw [← pow_add, show b + (a + b + 1 + 1) = a + 2 * (b + 1) by omega, pow_add, pow_mul]
  simp only [neg_one_sq, one_pow, mul_one]

/-- All allowed nonnegative powers on the two flags, grouped by the total edge codimension.
An index `k` in `s` selects the loop coefficient at power `k+1`. -/
def edge (s : Finset ℕ) (u : ℕ → Direction X → Index X → Coefficient) (z w : A[X]) :
    Matrix (Index X) (Index X) (Scalars Coefficient (Direction X)) :=
  ∑ k ∈ s, (∑ a ∈ Finset.range (k + 1), z^a * (-w)^(k - a)) •
    (coefficient X (k + 1) (u (k + 1)) * (presentation X).inverseGram)

private theorem reflected (s : Finset ℕ) (u : ℕ → Direction X → Index X → Coefficient)
    (hu : ∀ k ∈ s, ∀ d, Admissible X d (k + 1) (u (k + 1) d)) (w : A[X]) :
    (presentation X).inverseGram * (correction X s u w).transpose =
      -(correction X s u (-w) * (presentation X).inverseGram) := by
  simp only [correction, transpose_sum, transpose_smul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [inverseGram_adjoint X _ _ (hu k hk), smul_smul, ← neg_smul]
  congr 1
  rw [neg_eq_neg_one_mul w, mul_pow, pow_succ (-1 : A[X]) (k + 1)]
  ring

/-- The PPZ edge numerator is divisible by the sum of the two flag variables.
The explicit finite polynomial can therefore be used at opposite or nilpotent inputs. -/
theorem edge_identity (s : Finset ℕ) (u : ℕ → Direction X → Index X → Coefficient)
    (hu : ∀ k ∈ s, ∀ d, Admissible X d (k + 1) (u (k + 1) d)) (z w : A[X]) :
    (z + w) • edge X s u z w = (presentation X).inverseGram -
      (1 - correction X s u z) * (presentation X).inverseGram *
        (1 - correction X s u w).transpose := by
  let D := (presentation X).inverseGram
  have hdiv (k : ℕ) : (z + w) * (∑ a ∈ Finset.range (k + 1), z^a * (-w)^(k - a)) =
      z^(k + 1) - (-w)^(k + 1) := by
    simpa only [Nat.add_sub_cancel, sub_neg_eq_add, mul_comm (z + w)] using
      geom_sum₂_mul z (-w) (k + 1)
  have hR := reflected X s u hu w
  change D * _ = -(_ * D) at hR
  have cross : correction X s u z * D * (correction X s u w).transpose = 0 := by
    rw [Matrix.mul_assoc, hR, mul_neg, ← Matrix.mul_assoc, correction_mul, zero_mul, neg_zero]
  change _ = D - (1 - correction X s u z) * D * (1 - correction X s u w).transpose
  rw [transpose_sub, transpose_one, sub_mul, one_mul, mul_sub, mul_one, sub_mul, cross,
    sub_zero, hR, sub_neg_eq_add]
  simp only [edge, Finset.smul_sum, smul_smul, hdiv, sub_smul, Finset.sum_sub_distrib,
    correction, Finset.sum_mul, Matrix.smul_mul, D]
  abel

end
end AxiomaticGW.GKM.PrimitiveEdgeBivector

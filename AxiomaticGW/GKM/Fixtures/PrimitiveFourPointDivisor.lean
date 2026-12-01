/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPoint

/-!
# Anticanonical insertion in the primitive four-point graph action

The difference of the tangent sums cancels the spectral denominator. Each fixed
edge then contributes its three restriction differences once in each orientation.
Consequently the degree with an anticanonical insertion recovers the primitive
three-point tensor multiplied by the actual anticanonical degree of the curve.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open EquivariantCoefficients EquivariantCalibrationReplay
open SemisimpleCalibration FirstOrderFixedPoints
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

/-- Sum both oriented, raised fixed-point incidences against any two-colour test function. -/
theorem endpoint_contraction {K I E D : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype E] (e : I → K) (he : ∀ i, e i ≠ 0) (p : E → Pair I) (w : D → E → K)
    (d : D) (f : I → I → K) :
    ∑ i, ∑ j, (e i)⁻¹ * changeOfBasis e p w d (Pi.single j 1) i * f i j =
      ∑ t, w d t * ((f (p t).left (p t).right - f (p t).left (p t).left) +
        (f (p t).right (p t).right - f (p t).right (p t).left)) := by
  have row (i j : I) : (e i)⁻¹ * changeOfBasis e p w d (Pi.single j 1) i * f i j =
      ∑ t, (w d t * ((if i = (p t).left then 1 else 0) + (if i = (p t).right then 1 else 0))) *
        ((p t).diff (Pi.single j 1) * f i j) := by
    simp only [changeOfBasis, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> field_simp [he i] <;> ring
  have col (i : I) (v : Pair I) : (∑ j, v.diff (Pi.single j 1) * f i j) =
      f i v.right - f i v.left := by
    simp only [Pair.diff, Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [row]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [← Finset.mul_sum, col, mul_assoc]
  rw [← Finset.mul_sum]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (X : SurfaceTarget) (d : Direction X) (u a b c : Index X → Coefficient)

private theorem kernel_offDiagonal (i j : Index X) (h : i ≠ j) :
    kernel X d u i j = ((request X).euler i)⁻¹ *
      (-changeOfBasis (request X).euler (presentation X).pairs (presentation X).weights d
        (Pi.single j 1) i / gap X d i j) := by
  have hT := (projector_transition X d i j h).2
  rw [projector_coefficient, Pi.neg_apply] at hT
  rw [kernel, ((PrimitiveLoopTranslation.eq_iff X d u _).mp rfl).1 i j h, hT]

/-- All four-point primary inputs reduce to the three oriented pairs in the primitive
presentation. Each cubic weight acquires one inverse spectral gap and a fourth
restriction difference. Reversing the pair reverses the sign of both gap and cubic weight. -/
theorem degree_edges (v : Fin 4 → Index X → Coefficient) :
    degree X d u v =
      ∑ t, (presentation X).weights d t / gap X d ((presentation X).pairs t).right
          ((presentation X).pairs t).left *
        ∏ k, ((presentation X).pairs t).diff (v k) := by
  let S := presentation X
  let e := (request X).euler
  let f (i j : Index X) := (∏ k, (v k i - v k j)) / gap X d j i
  have hg (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
  have hf (i j : Index X) : f j i = -f i j := by
    dsimp only [f]
    simp only [Fin.prod_univ_four]
    rw [hg j i]
    ring
  have hz (i : Index X) : f i i = 0 := by simp only [f, Fin.prod_univ_four, sub_self,
    mul_zero, zero_div]
  have he (i : Index X) : e i ≠ 0 := by simpa only [e, ← request_eq X] using S.euler_ne i
  have entry (i j : Index X) :
      kernel X d u i j * (∏ k, (v k i - v k j)) =
        (e i)⁻¹ * changeOfBasis e S.pairs S.weights d (Pi.single j 1) i * f i j := by
    by_cases h : i = j
    · subst j
      simp only [hz, Fin.prod_univ_four, sub_self, mul_zero]
    · rw [kernel_offDiagonal X d u i j h]
      dsimp only [e, S, f]
      rw [hg, div_neg]
      ring
  apply mul_left_cancel₀ (by norm_num : (2 : Coefficient) ≠ 0)
  rw [two_mul_degree_prod]
  simp_rw [entry]
  rw [endpoint_contraction e he S.pairs S.weights d f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [hz, hz, hf (S.pairs t).left (S.pairs t).right]
  simp only [f, S, Pair.diff, Fin.prod_univ_four]
  ring

/-- Inserting the anticanonical tangent restriction into the fourth difference recovers
twice the primitive anticanonical degree times the three-point tensor. -/
theorem anticanonical_contraction :
    ∑ i, ∑ j, kernel X d u i j * ((request X).tangentSum i - (request X).tangentSum j) *
      (a i - a j) * (b i - b j) * (c i - c j) =
      2 * (energy X d : Coefficient) * cubic (presentation X).pairs (presentation X).weights
        d a b c := by
  let S := presentation X
  let e := (request X).euler
  let f (i j : Index X) := (a i - a j) * (b i - b j) * (c i - c j)
  have hn : (energy X d : Coefficient) ≠ 0 := by exact_mod_cast (energy_pos X d).ne'
  have he (i : Index X) : e i ≠ 0 := by simpa only [e, ← request_eq X] using S.euler_ne i
  have entry (i j : Index X) :
      kernel X d u i j * ((request X).tangentSum i - (request X).tangentSum j) *
        (a i - a j) * (b i - b j) * (c i - c j) =
      -(energy X d : Coefficient) * ((e i)⁻¹ * changeOfBasis e S.pairs S.weights d
        (Pi.single j 1) i * f i j) := by
    by_cases h : i = j
    · subst j
      simp only [f, sub_self, mul_zero]
    · have hB := kernel_offDiagonal X d u i j h
      have ht : (request X).tangentSum i - (request X).tangentSum j =
          gap X d i j * (energy X d : Coefficient) := (div_mul_cancel₀ _ hn).symm
      rw [hB, ht]
      dsimp only [f, S, e]
      field_simp [gap_ne_zero X d i j h]
  simp_rw [entry, ← Finset.mul_sum]
  rw [endpoint_contraction e he S.pairs S.weights d f, cubic]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [S, f, Pair.diff]
  ring

/-- The eight normalized graph columns satisfy the primitive anticanonical divisor identity
for any three fixed-point restrictions and any diagonal choice of the linear loop. -/
theorem anticanonical_degree :
    degree X d u ![(request X).tangentSum, a, b, c] =
      (energy X d : Coefficient) *
        cubic (presentation X).pairs (presentation X).weights d a b c := by
  apply mul_left_cancel₀ (by norm_num : (2 : Coefficient) ≠ 0)
  rw [two_mul_degree, ← mul_assoc]
  exact anticanonical_contraction X d u a b c

/-- In the held basis this compares every primitive four-point anticanonical degree against
its independent native equivariant three-point coefficient. -/
theorem anticanonical_basis_degree (i j k : Index X) :
    degree X d u ![(request X).tangentSum, (request X).restrictions.col i,
      (request X).restrictions.col j, (request X).restrictions.col k] =
      (energy X d : Coefficient) * SmallQuantumGeneratorComparison.tensor x y X d i j k := by
  rw [anticanonical_degree, ← request_eq X, (presentation X).cubic_basis]

end
end AxiomaticGW.GKM.PrimitiveFourPoint

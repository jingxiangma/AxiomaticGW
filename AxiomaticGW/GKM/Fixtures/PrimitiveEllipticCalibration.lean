/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveElliptic

/-! # Determining the primitive elliptic diagonal and flat-unit translation

On each active invariant pair the difference of tangent Euler classes is the
normalized anticanonical gap times the sum of the two anticanonical characters.
This cancels the moving classical Hodge insertion against the two off-diagonal
graph terms. Genus-one primary degrees on the toric basis can then determine
every diagonal entry of the primitive linear loop.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveElliptic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

variable (X : SurfaceTarget) (d : Direction X)

/-- Contract the basis displacement with an arbitrary fixed-point row. -/
theorem moving_sum (a v : Index X → Coefficient) :
    ∑ i, moving X d a i * v i = ∑ t,
      let p := (presentation X).pairs t
      (presentation X).weights d t * p.diff a *
        ((request X).euler p.left * v p.left + (request X).euler p.right * v p.right) := by
  simp only [moving, changeOfBasis, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The primitive loop entry is the projector coefficient divided by the
oriented gap. Transporting a fixed insertion to moving coordinates reverses its sign. -/
theorem off_diagonal (i j : Index X) (h : i ≠ j) :
    PrimitiveLoopTranslation.offDiagonal X d i j = -moving X d (Pi.single j 1) i /
      gap X d i j := by
  have ht := (projector_transition X d i j h).2
  rw [projector_coefficient, Pi.neg_apply] at ht
  simpa only [PrimitiveLoopTranslation.offDiagonal, if_neg h, moving] using ht

/-- The translation and marked-leg difference, with both oriented endpoints retained. -/
theorem difference_edges (a : Index X → Coefficient) :
    difference X d a = ∑ t, let p := (presentation X).pairs t
      (presentation X).weights d t * (p.diff (request X).euler / gap X d p.right p.left) *
        p.diff a := by
  let S := presentation X
  let e := (request X).euler
  let f (i j : Index X) := e i * (a i - a j) / gap X d j i
  have he (i : Index X) : e i ≠ 0 := by simpa only [e, ← request_eq X] using S.euler_ne i
  have hg (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
  have hz (i : Index X) : f i i = 0 := by simp only [f, sub_self, mul_zero, zero_div]
  have term (i j : Index X) :
      PrimitiveLoopTranslation.offDiagonal X d i j * (a i - a j) =
        (e i)⁻¹ * changeOfBasis e S.pairs S.weights d (Pi.single j 1) i * f i j := by
    by_cases h : i = j
    · subst j
      rw [sub_self, hz, mul_zero, mul_zero]
    · rw [off_diagonal X d i j h]
      change (-moving X d (Pi.single j 1) i / _) * _ =
        (e i)⁻¹ * moving X d (Pi.single j 1) i * (e i * (a i - a j) / gap X d j i)
      rw [hg]
      field_simp [he i, gap_ne_zero X d i j h]
  rw [difference]
  simp_rw [term]
  rw [PrimitiveFourPoint.endpoint_contraction e he S.pairs S.weights d f]
  apply Finset.sum_congr rfl
  intro t _
  rw [hz, hz]
  simp only [f, sub_zero, zero_sub, S, e, Pair.diff]
  rw [hg ((presentation X).pairs t).right ((presentation X).pairs t).left]
  ring

/-- For each active pair the difference of the Euler classes is controlled by the
actual anticanonical degree of that curve. Inactive pairs have zero cubic weight. -/
theorem pair_chern (t : Fin 3) :
    let p := (presentation X).pairs t
    (presentation X).weights d t = 0 ∨
      p.diff (request X).euler = gap X d p.right p.left *
        ((request X).tangentSum p.left + (request X).tangentSum p.right) := by
  dsimp only
  cases X <;> fin_cases d <;> fin_cases t <;> first
    | exact Or.inl rfl
    | right
      norm_num [presentation, request, gap, energy, Pair.diff, PlaneQuantumPairs.presentation,
        PlaneQuantumPairs.pairs, BlowupQuantumIdempotents.OneBlowup.presentation,
        BlowupQuantumIdempotents.OneBlowup.pairs, BlowupQuantumIdempotents.TwoBlowups.presentation,
        BlowupQuantumIdempotents.TwoBlowups.pairs, SurfaceFrames.Plane.request,
        SurfaceFrames.OneBlowup.request, SurfaceFrames.TwoBlowups.request,
        EquivariantCalibrationData.Plane.energy, EquivariantCalibrationData.OneBlowup.energy,
        EquivariantCalibrationData.TwoBlowups.energy, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four]
      ring

/-- The elliptic graph sees exactly half the primitive linear diagonal after cancellation
of the two leg operations with the change of the classical Hodge weight. -/
theorem primary_eq (c a : Index X → Coefficient) :
    primary X d c a = (∑ i, a i * c i) / 2 := by
  have he (i : Index X) := (presentation X).euler_ne i
  simp only [request_eq] at he
  have hb (i : Index X) : (request X).euler i * EllipticClassicalDiagonal.diagonal X i =
      -(request X).tangentSum i / 12 := by
    unfold EllipticClassicalDiagonal.diagonal
    field_simp [he i]
  have h : difference X d a + 12 * classicalWeight X d a = 0 := by
    rw [difference_edges, classicalWeight, moving_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    simp only [hb]
    rcases pair_chern X d t with hw | hχ
    · rw [hw]
      ring
    · have hne : ((presentation X).pairs t).right ≠ ((presentation X).pairs t).left := by
        cases X <;> fin_cases t <;> decide +kernel
      rw [hχ, mul_div_cancel_left₀ _ (gap_ne_zero X d _ _ hne)]
      ring
  unfold primary
  linear_combination h / 24

/-- Primary vanishing on the toric basis is equivalent to zero primitive diagonal. -/
theorem vanishing_iff (c : Index X → Coefficient) :
    (∀ j, primary X d c ((request X).restrictions.col j) = 0) ↔ c = 0 := by
  have hz (a : Index X → Coefficient) : primary X d 0 a = 0 := by
    simp only [primary_eq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]
  constructor
  · intro h
    exact unique_diagonal X d c 0 fun j ↦ (h j).trans (hz _).symm
  · rintro rfl
    exact fun _ ↦ hz _

/-- The diagonal-free completion fixes the quadratic unit translation by the native row sum. -/
theorem calibrated_translation :
    PrimitiveLoopTranslation.offDiagonal X d = PrimitiveLoopTranslation.withTranslation X d
      (PrimitiveLoopTranslation.offDiagonal X d *ᵥ 1) := by
  simpa only [linear, diagonal_zero', add_zero] using linear_translation X d 0

/-- Pair the actual two-point tail with the class-zero elliptic primary by lowering its
raised index. This avoids specializing the individual Euler denominators. -/
theorem tail_degree (m : Fin 3) (j : Index X) :
    EllipticClassicalReplay.primary X ((request X).restrictions *ᵥ (raised X m d).col j) =
      -(c1 X ⬝ᵥ (paired X m d).col j) / 24 := by
  have h := accepted X
  have hm := h.metric_eq
  rw [h.restrictions_eq, h.euler_eq] at hm
  have hcol : (tables X).metric *ᵥ (raised X m d).col j = (paired X m d).col j := by
    exact congrArg (fun A : Matrix (Index X) (Index X) Coefficient ↦ A.col j) (lower_raised X m d)
  rw [← hcol, hm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    (cup_restrict X).2, EllipticClassicalReplay.primary]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- A basis query uses the elliptic ancestor trace plus the projected, two-marked tail. -/
theorem descendant_eq (j : Index X) :
    descendant X d j = ((∑ t, let p := (presentation X).pairs t
      (presentation X).weights d t * p.diff ((request X).restrictions.col j) *
        ((request X).euler p.left + (request X).euler p.right)) -
      c1 X ⬝ᵥ (paired X 0 d).col j) / 24 := by
  have ht := moving_sum X d ((request X).restrictions.col j) 1
  simp only [Pi.one_apply, mul_one] at ht
  rw [descendant, ht, tail_degree]
  ring

end
end AxiomaticGW.GKM.PrimitiveElliptic

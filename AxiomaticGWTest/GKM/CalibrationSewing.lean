/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNativeTails
public import AxiomaticGW.GKM.Fixtures.SubmittedCalibration

/-! # Nonzero split contributions in the nonlinear sewing equation -/

@[expose] public section
namespace AxiomaticGWTest.GKM.CalibrationSewing
open AxiomaticGW.GKM.EquivariantCoefficients AxiomaticGW.GKM.EquivariantCalibrationReplay
open AxiomaticGW.GKM.CalibrationSewing

/-- In class 2H both endpoint contributions are 1/2 at the point/point entry. -/
theorem plane_double_tail : interior (row .plane 0) (tables .plane).inverseMetric 2 2 = -1 := by
  have h := congrFun (congrFun (coefficient_zero .plane 0) 2) 2
  change (1/2 : Coefficient) + (-1)^4 * (1/2) + _ = 0 at h
  linear_combination h

/-- The negative half in class 2E cancels a positive interior contribution. -/
theorem exceptional_double_tail :
    interior (row .hirzebruchOne 2) (tables .hirzebruchOne).inverseMetric 2 2 = 1 := by
  have h := congrFun (congrFun (coefficient_zero .hirzebruchOne 2) 2) 2
  change (-1/2 : Coefficient) + (-1)^2 * (-1/2) + _ = 0 at h
  linear_combination h

/-- The marked H,E₁ entry distinguishes the two mixed classes of equal energy. -/
theorem distinct_mixed_classes :
    interior (row .blowupTwo 0) (tables .blowupTwo).inverseMetric 1 2 = 0 ∧
    interior (row .blowupTwo 2) (tables .blowupTwo).inverseMetric 1 2 = 1 := by
  have h := congrFun (congrFun (coefficient_zero .blowupTwo 0) 1) 2
  have k := congrFun (congrFun (coefficient_zero .blowupTwo 2) 1) 2
  change (1 : Coefficient) + (-1)^2 * (-1) + _ = 0 at h
  change (-1 : Coefficient) + (-1)^2 * 0 + _ = 0 at k
  exact ⟨by linear_combination h, by linear_combination k⟩

open AxiomaticGW AxiomaticGW.GKM IncomingCalibrationOperators
open PrimitiveNovikovWindow (count direction curve surfaceMetric)

/-- On every retained primitive curve, lowering with the flat metric determines
the whole incoming operator, including its values on linear combinations. -/
theorem native_primitive (X : SurfaceTarget) (d : Fin (count X)) (m : Fin 3) :
    (operator X m (direction X d)).mulVecLin =
      PrimitivePacketTails.calibration X (m.val+1) (curve X d) := by
  have hη : ∀ i j b, b ∈ X.effective.bounded (PrimitiveNovikovWindow.bound X) →
      surfaceMetric X i j b = surfaceMetric X i j b := fun _ _ _ _ ↦ rfl
  apply (PrimitiveCubicNativeTails.operator_iff X d hη m _).mpr
  rw [PrimitiveCubicNativeTails.metric_eq X hη, operator_eq, SemisimpleCalibration.lower_raised]

/-- The ruling has energy two and is absent from the first positive F₁ window.
It still uses the submitted two-point operator, with both toric walls included. -/
theorem ruling_operator (m : Fin 3) :
    (operator .hirzebruchOne m 1).mulVecLin =
      GeneratorProjection.calibration .hirzebruchOne (m.val+1) ![0, 1] := by
  rw [generator_eq, show SmallQuantumGeneratorComparison.generator .hirzebruchOne 1 =
    ![0, 1] by decide +kernel]

/-- Using the incoming matrices preserves the nonzero interior contribution at 2E. -/
theorem native_exceptional_double :
    interiorOperators .hirzebruchOne (row .hirzebruchOne 2) 2 2 = 1 := by
  rw [interior_eq]
  exact exceptional_double_tail

/-- The two exceptional directions have equal energy but distinct E₁ columns. -/
theorem distinct_exceptional :
    operator .blowupTwo 0 0 2 2 ≠ operator .blowupTwo 0 1 2 2 := by
  change (-1 : Coefficient) ≠ 0
  exact neg_ne_zero.mpr one_ne_zero

/-- Transposition changes the point output at E₁. The hyperplane output
also retains a character term that disappears under ordinary specialization. -/
theorem ordered_attaching_node :
    operator .blowupTwo 1 0 4 2 = -1 ∧ operator .blowupTwo 1 0 2 4 = 0 ∧
      operator .blowupTwo 1 0 1 2 = -y := by
  refine ⟨rfl, rfl, ?_⟩
  change -1 * y = -y
  rw [neg_one_mul]

/-- The new three-generator interior is visible in an ordinary entry at
order two and a purely equivariant entry at order three. -/
theorem triple_interior :
    ((CalibrationTriple.cuts false).map CalibrationTriple.weight).sum 2 4 = 1 ∧
      ((CalibrationTriple.cuts true).map CalibrationTriple.weight).sum 1 4 = -x := by
  constructor
  · have h := congrFun (congrFun (CalibrationTriple.sewing false) 2) 4
    change (0 : Coefficient) + (-1)^2 * (-1) + _ = 0 at h
    linear_combination h
  · have h := congrFun (congrFun (CalibrationTriple.sewing true) 1) 4
    change 1 * y + (-1)^3 * (1 * y - 1 * x) + _ = 0 at h
    linear_combination h

/-- The same localized operator that enters the sewing equation has a
nonzero character contribution on iterating its second coefficient at E₁. -/
theorem exceptional_square :
    let S := (SubmittedCalibration.calibration .blowupTwo).coefficient 2
      (SmallQuantumGeneratorComparison.generator .blowupTwo 0)
    S (S (Pi.single 2 1)) 2 = x * y ∧ x * y ≠ 0 := by
  dsimp only
  have h := SubmittedCalibration.primitive .blowupTwo 1 0
  simp only [Fin.val_one, Nat.reduceAdd] at h
  rw [h, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.mul_apply]
  constructor
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (-1 : Coefficient) * 0 + ((-1 * x) * (-1 * y) +
      (0 * 0 + (0 * 0 + (0 * (-1) + 0)))) = _
    ring
  · exact mul_ne_zero x_ne_zero y_ne_zero

/-- The ordinary dimension rule kills this ψ-weighted divisor pair.
The archived equivariant answer is −x. Imposing the same grading on the
localized field would exclude the submitted two-point data. -/
theorem ordinary_degree_excludes_character
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory Coefficient (Fin 5 → Coefficient)
      CalibrationTriple.X.Curve CalibrationTriple.X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (hdim : Ω.graded.dimension = 2)
    (hc : Ω.c1Degree (SmallQuantumGeneratorComparison.generator .blowupTwo 0) = 1)
    (hH : Pi.single 1 1 ∈ Ω.graded.degree 1) (hE : Pi.single 2 1 ∈ Ω.graded.degree 1) :
    U.invariant 0 (Fin 2) (SmallQuantumGeneratorComparison.generator .blowupTwo 0)
      ![0, 1] ![Pi.single 1 1, Pi.single 2 1] ≠ paired .blowupTwo 1 0 1 2 := by
  have h := U.calibrationCoefficient_pairing_eq_zero_of_degree_ne 1
    (SmallQuantumGeneratorComparison.generator .blowupTwo 0) _ _ 1 1 hH hE
    (by rw [hdim, hc]; decide)
  rw [U.calibrationCoefficient_pairing] at h
  rw [h]
  change (0 : Coefficient) ≠ -1 * x
  rw [neg_one_mul]
  exact (neg_ne_zero.mpr x_ne_zero).symm

end AxiomaticGWTest.GKM.CalibrationSewing

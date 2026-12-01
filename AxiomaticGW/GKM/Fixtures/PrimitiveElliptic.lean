/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointDivisor
public import AxiomaticGW.GKM.Fixtures.EllipticClassicalGeometry

/-! # The primitive curve coefficient of the one-marked elliptic graph

A flat insertion moves in the primitive projector frame. The translation acts by
the row sums of the linear loop and the inverse leg acts on the insertion. At a
self-node both flags have the same colour. The two reciprocal metric factors
cancel there and the labelled graph has two automorphisms.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveElliptic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open GenusOnePsi (stableArity)
noncomputable section

variable (X : SurfaceTarget) (d : Direction X)

/-- Primitive coefficient of the insertion in the multiplicative projector coordinates. -/
def moving (a : Index X → Coefficient) : Index X → Coefficient :=
  changeOfBasis (request X).euler (presentation X).pairs (presentation X).weights d a

theorem spectrum_coefficient (a : Index X → Coefficient) :
    coeff (spectrum (request X).euler (presentation X).pairs (presentation X).weights
      (flat a)) d = moving X d a := by
  funext i
  change 0 + _ = _
  rw [zero_add]
  rfl

/-- The linear loop with its native off-diagonal entries and a candidate diagonal. -/
def linear (c : Index X → Coefficient) :=
  PrimitiveLoopTranslation.offDiagonal X d + Matrix.diagonal c

theorem linear_diagonal (c : Index X → Coefficient) (i : Index X) :
    linear X d c i i = c i := by
  simp only [linear, Matrix.add_apply, PrimitiveLoopTranslation.offDiagonal, ↓reduceIte,
    diagonal_apply_eq, zero_add]

theorem linear_translation (c : Index X → Coefficient) :
    linear X d c = PrimitiveLoopTranslation.withTranslation X d (linear X d c *ᵥ 1) := by
  apply (PrimitiveLoopTranslation.eq_iff X d _ _).mpr
  refine ⟨fun i j h ↦ ?_, rfl⟩
  simp only [linear, Matrix.add_apply, PrimitiveLoopTranslation.offDiagonal, if_neg h,
    diagonal_apply_ne _ h, add_zero]

/-- Contribution of the classical linear loop as the insertion moves in the quantum frame. -/
def classicalWeight (a : Index X → Coefficient) : Coefficient :=
  ∑ i, moving X d a i * EllipticClassicalDiagonal.diagonal X i

/-- The translation minus the inverse leg. The diagonal cancels before integration. -/
def difference (a : Index X → Coefficient) : Coefficient :=
  ∑ i, ∑ j, PrimitiveLoopTranslation.offDiagonal X d i j * (a i - a j)

theorem translation_sub_leg (c a : Index X → Coefficient) :
    (∑ i, a i * (linear X d c *ᵥ 1) i) - (∑ i, (linear X d c *ᵥ a) i) =
      difference X d a := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    rw [mul_comm, sub_self, sub_self, mul_zero]
  · simp only [linear, Matrix.add_apply, diagonal_apply_ne _ h, add_zero]
    ring

/-- The normalized raw loop is the diagonal of the linear coefficient, including
the variation of the classical marking. -/
def loopWeight (c a : Index X → Coefficient) : Coefficient :=
  (classicalWeight X d a + ∑ i, a i * linear X d c i i) /
    (GenusOnePsi.loopExpression.graph.automorphismCount : Coefficient)

/-- Degree of the primitive graph, after integrating κ₁ and ψ₁ on the elliptic base. -/
def primary (c a : Index X → Coefficient) : Coefficient :=
  difference X d a / 24 + (classicalWeight X d a + ∑ i, a i * c i) / 2

/-- The actual calibration puts the two-marked tail at the retained basis insertion. -/
def descendant (j : Index X) : Coefficient :=
  (∑ i, moving X d ((request X).restrictions.col j) i) / 24 +
    EllipticClassicalReplay.primary X
      ((request X).restrictions *ᵥ (raised X 0 d).col j)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The primitive coefficient on the elliptic base, prior to integration. -/
def classValue (c a : Index X → Coefficient) : C.H 1 (Fin 1) :=
  (∑ i, moving X d a i) • 1 +
    (classicalWeight X d a + ∑ i, a i * (linear X d c *ᵥ 1) i) •
      P.kappa U 1 (Fin 1) stableArity 1 -
    (classicalWeight X d a + ∑ i, (linear X d c *ᵥ a) i) • P.psi 1 (Fin 1) stableArity 0 +
    loopWeight X d c a • N.push 0 (Fin 1) stableArity 1

/-- The one-marked class has a TFT trace and one normalized divisor component. -/
theorem classValue_eq (c a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1) :
    classValue X d U N P c a =
      (∑ i, moving X d a i) • 1 + primary X d c a • N.push 0 (Fin 1) stableArity 1 := by
  rw [classValue, hk, hp, add_sub_assoc, ← sub_smul, add_sub_add_left_eq_sub,
    translation_sub_leg, smul_smul, add_assoc, ← add_smul, loopWeight,
    GenusOnePsi.loop_automorphisms]
  simp only [linear_diagonal, Nat.cast_ofNat, primary, div_eq_mul_inv, one_mul]

/-- With the usual three-point volume, integration gives the primary functional. -/
theorem integrate_class (c a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    I.integrate 1 (Fin 1) stableArity (classValue X d U N P c a) = primary X d c a := by
  rw [classValue_eq X d U N P c a hk hp, map_add, map_smul, map_smul,
    I.integrate_of_degree_ne 1 (Fin 1) stableArity 0 1 SetLike.GradedOne.one_mem (by decide),
    smul_zero, zero_add, N.integrate_push, vol, smul_eq_mul, mul_one]

/-- Equal primary degrees in the entire toric basis fix the primitive diagonal.
The inverse restriction table transports these tests to each individual projector. -/
theorem unique_diagonal (b c : Index X → Coefficient)
    (h : ∀ j, primary X d b ((request X).restrictions.col j) =
      primary X d c ((request X).restrictions.col j)) : b = c := by
  have hv : Matrix.vecMul b (request X).restrictions =
      Matrix.vecMul c (request X).restrictions := by
    funext j
    have hj := h j
    simp only [primary, add_right_inj, div_left_inj' (by norm_num : (2 : Coefficient) ≠ 0)] at hj
    simpa only [vecMul, dotProduct, col_apply, mul_comm] using hj
  have hinv := (accepted X).restrictions_inverse
  rw [(accepted X).restrictions_eq] at hinv
  have he := congrArg (fun v ↦ Matrix.vecMul v (tables X).inverse) hv
  simpa only [vecMul_vecMul, hinv, vecMul_one] using he

end
end AxiomaticGW.GKM.PrimitiveElliptic

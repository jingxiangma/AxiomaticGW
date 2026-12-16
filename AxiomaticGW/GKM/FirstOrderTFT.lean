/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.FixedPointTFT
public import AxiomaticGW.GKM.FirstOrderFixedPoints
public import AxiomaticGW.CohFT.Classification
public import AxiomaticGW.CohFT.Transport

/-! # The topological CohFT of the first-order quantum projector algebra

The primitive spectral basis diagonalizes multiplication over a square-zero
Novikov ring. Its Euler elements are the reciprocals of the actual projector
norms. Transport gives a CohFT over the constant curve model in the flat basis,
including the variation of both the marking and the Euler element. -/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.FirstOrderTFT
open FirstOrderFixedPoints

variable {K I D E : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype E]
    (e : I → K) (p : E → Pair I) (w : D → E → K) (he : ∀ i, e i ≠ 0)

/-- The inverse norm of each quantum projector is an actual unit over the
square-zero coefficient ring. -/
def euler (i : I) : (Scalars K D)ˣ where
  val := inverseNorm e p w i
  inv := norm e p w i
  val_inv := (mul_comm _ _).trans (norm_mul_inverseNorm e p w he i)
  inv_val := norm_mul_inverseNorm e p w he i

variable [Algebra ℚ K]

/-- The scalar topological theory, transported from the moving spectral
coordinates to the original flat fixed-point coordinates. -/
def theory : CohFT (Scalars K D) (I → Scalars K D)
    (constantStableCurveCohomology (Scalars K D)) :=
  (FixedPointAlgebra.algebra (euler e p w he)).toTopologicalCohFT.toConstantCohFT.comap
    (spectrumEquiv e p w)

/-- The fixed-point formula for all labelled insertions in all stable genera. -/
theorem omega (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → I → Scalars K D) :
    (theory e p w he).omega g S h a =
      ∑ i, norm e p w i * inverseNorm e p w i ^ g * ∏ s, spectrum e p w (a s) i := by
  change (FixedPointAlgebra.algebra (euler e p w he)).correlator g S
      (fun s ↦ spectrum e p w (a s)) = _
  exact FixedPointTFT.correlator_eq _ _ _

/-- The flat unit is the constant family of ones after quantum change of basis. -/
theorem unit_eq : (theory e p w he).unit = 1 := by
  apply spectrum_injective e p w
  rw [spectrum_one]
  exact spectrum_interpolate e p w 1

/-- On each pair of genuine projectors this is exactly the original Gram
matrix, including all primitive curve directions. -/
theorem pairing_projectors (i j : I) :
    (theory e p w he).pairing.form (projector e p w i) (projector e p w j) =
      metric e (projector e p w i) (projector e p w j) := by
  change (FixedPointAlgebra.algebra (euler e p w he)).pairing.form
      (spectrum e p w (interpolate e p w (Pi.single i 1)))
      (spectrum e p w (interpolate e p w (Pi.single j 1))) = _
  rw [spectrum_interpolate, spectrum_interpolate, FixedPointAlgebra.algebra_pairing_idempotents]
  by_cases hij : i = j
  · subst j
    rw [projector_norm, FixedPointAlgebra.metricMatrix, Matrix.diagonal_apply_eq]
    rfl
  · rw [metric_orthogonal e p w he i j hij, FixedPointAlgebra.metricMatrix,
      Matrix.diagonal_apply_ne _ hij]

private def flatEuler (i : I) : (Scalars K D)ˣ :=
  Units.map (algebraMap K (Scalars K D)).toMonoidHom (Units.mk0 (e i) (he i))

omit [Algebra ℚ K] in
private theorem flat_pairing (a b : I → Scalars K D) :
    (FixedPointAlgebra.algebra (flatEuler (D := D) e he)).pairing.form a b = metric e a b := by
  change FixedPointAlgebra.counit (flatEuler (D := D) e he) (a * b) = _
  rw [FixedPointAlgebra.counit_apply]
  change (∑ i, (TrivSqZeroExt.inl ((e i)⁻¹) : Scalars K D) * (a i * b i)) = _
  apply TrivSqZeroExt.ext
  · simp only [metric, pairing, constPart, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mk, mul_assoc]
  · funext d
    simp only [metric, pairing, constPart, coeff, TrivSqZeroExt.snd_sum, Finset.sum_apply,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
      op_smul_eq_smul, Pi.smul_apply, Pi.zero_apply, Pi.add_apply, smul_eq_mul, mul_zero, add_zero,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Equality with the original metric on all states over the Novikov ring. -/
theorem pairing_eq (a b : I → Scalars K D) :
    (theory e p w he).pairing.form a b = metric e a b := by
  rw [← flat_pairing e he]
  have hf : (theory e p w he).pairing.form =
      (FixedPointAlgebra.algebra (flatEuler (D := D) e he)).pairing.form := by
    apply (primitiveBasis e p w).ext
    intro i
    apply (primitiveBasis e p w).ext
    intro j
    rw [primitiveBasis_apply, primitiveBasis_apply, flat_pairing, pairing_projectors]
  rw [hf]

/-- The stable three-point tensor uses the original flat product and metric. -/
theorem threePoint (a b c : I → Scalars K D) :
    (theory e p w he).omega 0 (Fin 3) StableArity.zero_fin_three ![a,b,c] =
      metric e (product e p w a b) c := by
  rw [← pairing_eq e p w he, omega]
  change _ = (FixedPointAlgebra.algebra (euler e p w he)).pairing.form
    (spectrum e p w (product e p w a b)) (spectrum e p w c)
  rw [spectrum_product]
  change _ = FixedPointAlgebra.counit (euler e p w he)
    ((spectrum e p w a * spectrum e p w b) * spectrum e p w c)
  rw [FixedPointAlgebra.counit_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_zero, mul_one, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Pi.mul_apply]
  change norm e p w i * (spectrum e p w a i * spectrum e p w b i * spectrum e p w c i) =
    norm e p w i * ((spectrum e p w a i * spectrum e p w b i) * spectrum e p w c i)
  rfl

/-- Extracting a primitive curve coefficient recovers the full cubic source
tensor before ordinary specialization. -/
theorem threePoint_coefficient (a b c : I → K) (d : D) :
    ((theory e p w he).omega 0 (Fin 3) StableArity.zero_fin_three
      ![flat a, flat b, flat c]).snd d = cubic p w d a b c := by
  rw [threePoint]
  change pairing e (coeff (product e p w (flat a) (flat b)) d) c +
    pairing e _ (fun _ ↦ 0) = _
  rw [product_pairing e p w he]
  simp only [FirstOrderFixedPoints.pairing, mul_zero, Finset.sum_const_zero, add_zero]

/-- The primitive coefficient of the genus-two trace. Both the Euler element
and a flat marking vary when expressed in the moving basis. -/
theorem genusTwo_oneMark (a : I → K) (d : D) (h : StableArity 2 (Fin 1)) :
    ((theory e p w he).omega 2 (Fin 1) h (fun _ ↦ flat a)).snd d =
      ∑ i, (e i * changeOfBasis e p w d a i +
        2 * e i * changeOfBasis e p w d (Pi.single i 1) i * a i) := by
  rw [omega]
  simp only [Fin.prod_univ_one, pow_two, ← mul_assoc, norm_mul_inverseNorm e p w he, one_mul,
    TrivSqZeroExt.snd_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inverseNorm, spectrum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, Pi.add_apply,
    Pi.zero_apply, zero_add, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul,
    show constPart (flat (D := D) a) = a from rfl]
  ring

/-- For a class-valued CohFT over the same truncated Novikov ring, agreement of
the metric and the scalar three-point tensor suffices for every topological
coefficient. Positive cohomological degrees of the input theory are unrestricted. -/
theorem scalarOmega_eq {C : StableCurveCohomology (Scalars K D)}
    (Ω : CohFT (Scalars K D) (I → Scalars K D) C) (Z : ConnectedDegreeZero C)
    (hpair : Ω.pairing = (theory e p w he).pairing)
    (hthree : Ω.scalarOmega Z 0 (Fin 3) StableArity.zero_fin_three =
      (theory e p w he).omega 0 (Fin 3) StableArity.zero_fin_three)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    Ω.scalarOmega Z g S h = (theory e p w he).omega g S h :=
  (Ω.topologicalPart Z).omega_eq_of_threePoint (theory e p w he).toTopologicalCohFT
    hpair hthree g S h

end AxiomaticGW.GKM.FirstOrderTFT

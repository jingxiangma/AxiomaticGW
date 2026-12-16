/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
public import AxiomaticGW.GKM.Fixtures.GenusTwoCubicMoment
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDiagonal

/-! # A marked genus-two test for the odd diagonal

At one fixed projector the degree-three graph weights are affine in the
cubic logarithm. Their finite difference therefore computes the coefficient
of a square-zero displacement exactly. This tests the diagonal part alone.
To use a geometric marked integral one must also identify its other terms.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicResponse

open EquivariantCoefficients EquivariantCalibrationReplay RelationCertificate
open BlowupQuantumIdempotents (Index Direction)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (weight profile weight_eq cubicLog)
open GenusTwoClassicalCubicRows (representative columns cubic)
open PrimitiveCubicConnection (variation ClassicalPart Equation)
open PrimitiveQuadraticLoop (Mat quadratic)

variable (X : SurfaceTarget) (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ)

/-- Evaluate the 49 one-marked cubic profiles on the fixed-point projector
at `i`, allowing the coefficient of the logarithm at order three to vary. -/
def pairing (i : Index X) (c : Coefficient) : Coefficient :=
  ∑ j, weight ((request X).euler i) (diagonal X i) c 1 (profile (representative j)) *
    (ev (StrataModule.basis (columns j)) : Coefficient)

/-- The triple linear term cancels. The remaining coefficient is the
evaluation of the cubic row, including the decorated symmetry factors. -/
theorem pairing_sub (i : Index X) (c s : Coefficient) :
    pairing X ev i (c + s) - pairing X ev i c =
      (request X).euler i * s * (ev (interpret columns cubic) : Coefficient) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [pairing, pairing, ← Finset.sum_sub_distrib, interpret_apply, map_sum,
    Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_eq _ _ _ _ he, weight_eq _ _ _ _ he, map_smul, smul_eq_mul, Rat.cast_mul]
  ring

/-- The diagonal contribution in direction `d`, relative to the classical
cubic logarithm at the same fixed point. -/
def response (Y : Mat X) (d : Direction X) (i : Index X) : Coefficient :=
  pairing X ev i (cubicLog X i + variation X d Y i i) - pairing X ev i (cubicLog X i)

/-- The marked cotangent pairing detects the displacement with nonzero
slope equal to one twenty-fourth of the tangent Euler class. -/
theorem response_eq (h : ev (interpret columns cubic) = 1 / 24)
    (Y : Mat X) (d : Direction X) (i : Index X) :
    response X ev Y d i = (request X).euler i * variation X d Y i i / 24 := by
  rw [response, pairing_sub, h, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    ← mul_div_assoc, mul_one]

/-- Vanishing of the response determines exactly the chosen diagonal entry. -/
theorem response_zero_iff (h : ev (interpret columns cubic) = 1 / 24)
    (Y : Mat X) (d : Direction X) (i : Index X) :
    response X ev Y d i = 0 ↔ variation X d Y i i = 0 := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [response_eq X ev h, div_eq_zero_iff, mul_eq_zero]
  simp only [he, show (24 : Coefficient) ≠ 0 by norm_num, false_or, or_false]

/-- A single retained curve can be tested even when other generators lie
outside the energy window. Only the diagonal response has to vanish. -/
theorem variation_iff (h : ev (interpret columns cubic) = 1 / 24)
    (Y : Mat X) (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y)
    (d : Direction X) :
    PrimitiveCubicTransport.cubic X d = variation X d Y ↔
      ∀ i, response X ev Y d i = 0 := by
  simp only [response_zero_iff X ev h]
  constructor
  · intro he i
    rw [← he, PrimitiveCubicTransport.cubic_diagonal]
  intro hz
  funext i j
  by_cases hij : i = j
  · subst j
    rw [PrimitiveCubicTransport.cubic_diagonal, hz]
  rw [PrimitiveCubicDiagonal.off_diagonal X Y hY hQ d i j hij,
    PrimitiveCubicConnection.cubic_variation]

/-- Within the solutions of the equation after order two, the projector
tests determine the entire matrix without an order-four extension. -/
theorem eq_iff (h : ev (interpret columns cubic) = 1 / 24)
    (Y : Mat X) (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y) :
    Y = PrimitiveCubicLoop.cubic X ↔ ∀ d i, response X ev Y d i = 0 := by
  simp only [← variation_iff X ev h Y hY hQ]
  constructor
  · rintro rfl d
    exact (PrimitiveCubicConnection.cubic_variation X d).symm
  intro hr
  apply PrimitiveCubicDiagonal.eq_of_diagonal X Y hY hQ
  intro d i
  rw [PrimitiveCubicConnection.cubic_variation, hr d]

open GenusTwoClassicalCubicRows GenusTwoLocalizationClass GenusTwoHodgeNormalization
open PointTarget.DVVCalculation GenusTwoCubicMoment

/-- A concrete version using the marked cotangent integral on the rational
strata. Its hypotheses concern the source curves. Relating the residual
pairings to localization on stable maps is a separate comparison. -/
theorem marked_iff {C : StableCurveCohomology ℚ}
    {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (P : PsiClasses C) (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) (hb : bothRefinements.Compatible A F N)
    (hc : ∀ j, cubicWitness.weights j ≠ 0 → (A 2 (Fin 1)).map (interpret columns (rows j)) = 0)
    (hw : ∀ j, boundaryWitness.weights j ≠ 0 → (A 2 (Fin 1)).map (interpret columns (rows j)) = 0)
    (dvv : PointTarget.DVVRecursion P I) (zero : value P I 0 [0, 0, 0] = 1)
    (one : value P I 1 [1] = 1 / 24)
    (Y : Mat X) (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y) :
    Y = PrimitiveCubicLoop.cubic X ↔
      ∀ d i, response X (evaluate P I (A 2 (Fin 1))) Y d i = 0 :=
  eq_iff X _ (evaluate_cubic P B E hb hc hw dvv zero one) Y hY hQ

end AxiomaticGW.GKM.PrimitiveCubicResponse

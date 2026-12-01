/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeNormalizedPacket
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliTaylor
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalDivisor

/-! # The cubic Hodge factor on the one-marked genus-two curve

The Picard boundary and normalization of the Hodge bundle express the product
of its two Chern classes as a single raw gluing of rational curves. The
toric coefficient retains the nonzero cubic logarithm of the classical loop.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open EquivariantCalibrationReplay EquivariantCoefficients
open EllipticClassicalDiagonal (tangent diagonal tangent_frame tangent_ne_zero)
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass GenusTwoHodgeNormalization

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The loop branch of the discriminant vanishes after multiplying by λ₂.
The surviving separating graph has a rational normalization loop at each vertex. -/
theorem hodge_boundary (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) :
    (D.first 1 : C.H 2 (Fin 1)) * D.second 1 =
      (1 / 2880 : ℚ) • bothRefinements.classValue F N := by
  obtain ⟨_, hl, _, hs⟩ := boundary_products F N E
  rw [mul_comm, B.first, HodgeGenusTwoPicard.map_degree_one _ B.row,
    HodgeGenusTwoPicard.map_boundary A F N B.loopMap B.separatingMap,
    mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, hl, hs]
  rw [smul_zero, zero_add, smul_smul, smul_smul]
  norm_num

/-- The cubic of the first Chern class uses the already realized Mumford square. -/
theorem hodge_cube (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : Normalization D N) (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A) :
    (D.first 1 : C.H 2 (Fin 1)) ^ 3 =
      (1 / 1440 : ℚ) • bothRefinements.classValue F N := by
  rw [pow_succ, GenusTwoHodgeNormalizedPacket.square B E S, mul_assoc,
    mul_comm (D.second 1 : C.H 2 (Fin 1)) (D.first 1 : C.H 2 (Fin 1)),
    hodge_boundary B E, two_mul, ← add_smul]
  norm_num

variable (X : SurfaceTarget) (i : Index X)

/-- Cubic logarithm evaluated in the two actual tangent characters. -/
noncomputable def cubicLog : Coefficient :=
  ClassicalBernoulliLoop.logWeight (tangent X i 0) (tangent X i 1) 3

/-- The two cubic contributions (three linear generators and one cubic
generator) give the inverse tangent sum from the native Hodge expansion. -/
theorem cubic_character :
    (request X).euler i * (576 * diagonal X i ^ 3 + 120 * cubicLog X i) =
      -((tangent X i 0)⁻¹ + (tangent X i 1)⁻¹) := by
  rw [cubicLog, ClassicalBernoulliLoop.logWeight_three, diagonal,
    (tangent_frame X i).1, (tangent_frame X i).2]
  field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1]
  ring

end AxiomaticGW.GKM.GenusTwoClassicalCubic

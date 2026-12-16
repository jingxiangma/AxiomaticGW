/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoCotangentBaseChange
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveTruncation

/-! # Primitive descendants from the classical surface graph and rational curve geometry

A single identification of the degree-zero one-point class supplies all its
ancestor moments. The rational top cotangent integral and the localized moments
use the same coefficient map and proper pushforward.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (stable HodgeClasses)
open GenusTwoClassicalComparison (PacketRelations graph)
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)

namespace GenusTwoPrimitiveGeometry

/-- Geometric input for the degree-zero genus-two one-point graph. The rational
tautological rows are imposed on cohomology classes before any integration. -/
structure ClassicalRealization (P : PsiClasses C) (I : StableCurveIntegration C) where
  /-- Rational cohomology of the stable curves supporting the tautological calculation. -/
  curves : StableCurveCohomology ℚ
  /-- Rational integration on the moduli of curves. -/
  integration : StableCurveIntegration curves
  /-- Marked cotangent classes on rational cohomology. -/
  psi : PsiClasses curves
  /-- Rational Hodge Chern classes. -/
  hodge : HodgeClasses curves
  /-- Pushforward from a separating boundary. -/
  separating : SeparatingPushforward curves integration
  /-- Pushforward from a nonseparating boundary. -/
  nonseparating : NonseparatingPushforward curves integration
  /-- Realization of the rational strata in every required marked type. -/
  strata : ∀ g S, [Fintype S] → StrataRealization curves g S
  /-- Naturality of the Hodge bundle. -/
  natural : hodge.Natural
  /-- The realized Picard relation for the first Hodge class. -/
  picard : GenusTwoHodgePicardMoments.PicardRealization hodge separating nonseparating strata
  /-- Restriction of the Hodge classes to the boundary normalization. -/
  normalization : GenusTwoHodgeNormalization.Normalization hodge nonseparating
  /-- Realization of the second Hodge class. -/
  second : GenusTwoHodgeNormalizedPacket.SecondRealization hodge separating nonseparating strata
  /-- The two rational boundary refinements act by geometric pullback and pushforward. -/
  refinements :
    GenusTwoHodgeNormalization.bothRefinements.Compatible strata separating nonseparating
  /-- Vanishing of the cubic boundary rows with nonzero witness coefficient. -/
  cubic : ∀ j, GenusTwoClassicalCubicRows.boundaryWitness.weights j ≠ 0 →
    (strata 2 (Fin 1)).map (RelationCertificate.interpret GenusTwoClassicalCubicRows.columns
      (GenusTwoClassicalCubicRows.rows j)) = 0
  /-- Tautological relations in the degree-zero graph packet. -/
  relations : PacketRelations (strata 2 (Fin 1)).map
  /-- The undecorated fundamental stratum represents the unit. -/
  fundamental : (strata 2 (Fin 1)).map (StrataModule.basis
    (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)) = 1
  /-- Point-target recursion for cotangent integrals. -/
  dvv : PointTarget.DVVRecursion psi integration
  /-- The elliptic cotangent boundary row and its nonseparating gluing. -/
  elliptic : GenusTwoHodgeGeometricVertex.EllipticPsi psi separating nonseparating strata
  /-- Three-point volume of the rational curve. -/
  volume : integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1
  /-- Extension of rational classes, preserving the cotangent line and proper integration. -/
  coefficients : GenusTwoCotangentBaseChange.Comparison psi integration P I
  /-- The actual degree-zero surface class is the realized toric graph at the given insertion. -/
  degreeZero : ∀ a, Ω.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a) =
    coefficients.lift (graph (strata 2 (Fin 1)).map X ((request X).restrictions *ᵥ a))

namespace ClassicalRealization

variable {X Ω} {P : PsiClasses C} {I : StableCurveIntegration C}
    (R : ClassicalRealization X Ω P I)
include R

/-- Every degree-zero ancestor moment follows from the same class identification. -/
theorem ancestor (k : ℕ) (a : Index X → Coefficient) :
    Ω.ancestorInvariant P I 2 (Fin 1) (stable 1) 0 (fun _ ↦ k) (fun _ ↦ a) =
      GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) k := by
  rw [Ω.ancestorInvariant_apply, R.degreeZero, R.coefficients.pairing_eq]
  exact GenusTwoClassicalAncestors.integrate_graph R.psi R.natural R.picard R.normalization
    R.second R.refinements R.cubic R.relations R.fundamental R.dvv R.elliptic R.volume X _ k

/-- The same rational relations and coefficient change determine the top cotangent integral. -/
theorem top_cotangent :
    I.integrate 2 (Fin 1) (stable 1) (P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ 4)) =
      1 / 1152 :=
  R.coefficients.integral_eq R.dvv R.volume
    (GenusTwoHodgeGeometricVertex.elliptic_integral R.psi R.elliptic R.volume)

end ClassicalRealization
end GenusTwoPrimitiveGeometry

open GenusTwoPrimitiveGeometry (ClassicalRealization)

variable {I : StableCurveIntegration C} {P : PsiClasses C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

namespace GenusTwoPrimitiveQuartic

/-- Primitive fourth descendant from the genus-zero tensor, the surface class at degree zero,
rational curve geometry and three two-point localization columns. -/
theorem geometric_from_graph (Z : ConnectedDegreeZero C) (d : Direction X)
    (K : RationalTailIntersection G T P) (H : MatchesCurveResolved X Ω Z) (j : Index X)
    (R : ClassicalRealization X Ω P I)
    (hloc : ∀ k ∈ Finset.range 3, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j) :
    M.invariant I 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ 4) (fun _ ↦ Pi.single j 1) =
      value X d j :=
  geometric_from_curve_resolved X Ω Z d K H j R.top_cotangent hloc (fun s ↦ R.ancestor s.val)

end GenusTwoPrimitiveQuartic

namespace GenusTwoPrimitiveHigh

variable {Ω}

/-- At every higher power, the single degree-zero class fixes all four rational-tail moments. -/
theorem geometric_from_graph (d : Direction X) (K : RationalTailIntersection G T P)
    (m : ℕ) (j : Index X) (R : ClassicalRealization X Ω P I)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ k ∈ Finset.Ico m (m + 4), ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j) :
    M.invariant I 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ m+5) (fun _ ↦ Pi.single j 1) =
      value X d m j :=
  geometric X d K m j hmetric hloc (fun s ↦ R.ancestor s.val)

end GenusTwoPrimitiveHigh
end AxiomaticGW.GKM
